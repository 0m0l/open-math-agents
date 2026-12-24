import OMAStatements.S_arxiv_2210_13675
import Mathlib

open CliffordAlgebra

private lemma polar_add_self_eq_ι_mul {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    (Q : QuadraticForm R L) (m v : L) :
    ι Q m * ι Q v + ι Q v * ι Q m =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q m v) := by
  have h1 := ι_sq_scalar Q (m + v)
  have h2 := ι_sq_scalar Q m
  have h3 := ι_sq_scalar Q v
  rw [map_add, add_mul, mul_add, mul_add] at h1
  have hsub : ι Q m * ι Q v + ι Q v * ι Q m =
      algebraMap R (CliffordAlgebra Q) (Q (m + v)) - algebraMap R (CliffordAlgebra Q) (Q m) -
        algebraMap R (CliffordAlgebra Q) (Q v) := by
    rw [← h1, ← h2, ← h3]; abel
  rw [hsub, ← map_sub, ← map_sub]
  rfl

private lemma ι_mul_sub_involute_mul_ι {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    (Q : QuadraticForm R L) (m : L) (z : CliffordAlgebra Q) :
    ι Q m * z - involute z * ι Q m = contractLeft (Q.polarBilin m) z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [Algebra.commutes, contractLeft_algebraMap]
  | add x y hx hy =>
    rw [mul_add, map_add, add_mul, map_add, ← hx, ← hy]
    abel
  | ι_mul b v hb =>
    rw [contractLeft_ι_mul, ← hb]
    have hp := polar_add_self_eq_ι_mul Q m v
    have hi : involute (ι Q v * b) = -(ι Q v * involute b) := by
      simp [map_mul, involute_ι]
    rw [hi, neg_mul]
    have halg : Q.polarBilin m v • b =
        algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q m v) * b := by
      simp [Algebra.smul_def]
    rw [halg, ← hp]
    noncomm_ring

private lemma mul_reverse_comm_ι_of_conj {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] (Q : QuadraticForm R L) (u : (CliffordAlgebra Q)ˣ)
    (hinv : ∀ m : L, (↑u⁻¹ : CliffordAlgebra Q) * ι Q m * (u : CliffordAlgebra Q) ∈
      LinearMap.range (ι Q)) (m : L) :
    (u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q) * ι Q m =
      ι Q m * ((u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q)) := by
  have hr1 : reverse (u : CliffordAlgebra Q) * reverse (↑u⁻¹ : CliffordAlgebra Q) = 1 := by
    rw [← reverse.map_mul, Units.inv_mul, reverse.map_one]
  have hr2 : reverse (↑u⁻¹ : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q) = 1 := by
    rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]
  obtain ⟨m', hm'⟩ := hinv m
  have h2 : (u : CliffordAlgebra Q) * ι Q m' * (↑u⁻¹ : CliffordAlgebra Q) = ι Q m := by
    rw [hm']; simp [mul_assoc]
  have h3 : reverse (↑u⁻¹ : CliffordAlgebra Q) * ι Q m' * reverse (u : CliffordAlgebra Q) =
      ι Q m := by
    have := congrArg (reverse (Q := Q)) h2
    simpa [reverse.map_mul, reverse_ι, mul_assoc] using this
  have h4 : reverse (u : CliffordAlgebra Q) * ι Q m * reverse (↑u⁻¹ : CliffordAlgebra Q) =
      ι Q m' := by
    rw [← h3]
    calc reverse (u : CliffordAlgebra Q) *
            (reverse (↑u⁻¹ : CliffordAlgebra Q) * ι Q m' * reverse (u : CliffordAlgebra Q)) *
            reverse (↑u⁻¹ : CliffordAlgebra Q)
        = (reverse (u : CliffordAlgebra Q) * reverse (↑u⁻¹ : CliffordAlgebra Q)) * ι Q m' *
            (reverse (u : CliffordAlgebra Q) * reverse (↑u⁻¹ : CliffordAlgebra Q)) := by
              simp only [mul_assoc]
      _ = ι Q m' := by rw [hr1, one_mul, mul_one]
  have h5 : reverse (u : CliffordAlgebra Q) * ι Q m * reverse (↑u⁻¹ : CliffordAlgebra Q) =
      (↑u⁻¹ : CliffordAlgebra Q) * ι Q m * (u : CliffordAlgebra Q) := h4.trans hm'
  calc (u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q) * ι Q m
      = (u : CliffordAlgebra Q) *
          (reverse (u : CliffordAlgebra Q) * ι Q m * reverse (↑u⁻¹ : CliffordAlgebra Q)) *
          reverse (u : CliffordAlgebra Q) := by
            rw [mul_assoc, mul_assoc, mul_assoc, hr2, mul_one, ← mul_assoc]
    _ = (u : CliffordAlgebra Q) *
          ((↑u⁻¹ : CliffordAlgebra Q) * ι Q m * (u : CliffordAlgebra Q)) *
          reverse (u : CliffordAlgebra Q) := by rw [h5]
    _ = ι Q m * ((u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q)) := by
          calc (u : CliffordAlgebra Q) *
                  ((↑u⁻¹ : CliffordAlgebra Q) * ι Q m * (u : CliffordAlgebra Q)) *
                  reverse (u : CliffordAlgebra Q)
              = ((u : CliffordAlgebra Q) * (↑u⁻¹ : CliffordAlgebra Q)) *
                  (ι Q m * ((u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q))) := by
                    simp only [mul_assoc]
            _ = ι Q m * ((u : CliffordAlgebra Q) * reverse (u : CliffordAlgebra Q)) := by
                    rw [Units.mul_inv, one_mul]

private lemma reverse_mul_comm_ι_of_conj {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] (Q : QuadraticForm R L) (g : (CliffordAlgebra Q)ˣ)
    (hfwd : ∀ m : L, (g : CliffordAlgebra Q) * ι Q m * (↑g⁻¹ : CliffordAlgebra Q) ∈
      LinearMap.range (ι Q)) (m : L) :
    reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) * ι Q m =
      ι Q m * (reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q)) := by
  have hcomm_inv := mul_reverse_comm_ι_of_conj Q g⁻¹ (by simpa using hfwd) m
  have hr1 : reverse (g : CliffordAlgebra Q) * reverse (↑g⁻¹ : CliffordAlgebra Q) = 1 := by
    rw [← reverse.map_mul, Units.inv_mul, reverse.map_one]
  have hr2 : reverse (↑g⁻¹ : CliffordAlgebra Q) * reverse (g : CliffordAlgebra Q) = 1 := by
    rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]
  set a : CliffordAlgebra Q := reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := (↑g⁻¹ : CliffordAlgebra Q) * reverse (↑g⁻¹ : CliffordAlgebra Q)
  have hab : a * b = 1 := by
    calc a * b = reverse (g : CliffordAlgebra Q) *
            ((g : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q)) *
            reverse (↑g⁻¹ : CliffordAlgebra Q) := by simp only [a, b, mul_assoc]
      _ = 1 := by rw [Units.mul_inv, mul_one, hr1]
  have hba : b * a = 1 := by
    calc b * a = (↑g⁻¹ : CliffordAlgebra Q) *
            (reverse (↑g⁻¹ : CliffordAlgebra Q) * reverse (g : CliffordAlgebra Q)) *
            (g : CliffordAlgebra Q) := by simp only [a, b, mul_assoc]
      _ = 1 := by rw [hr2, mul_one, Units.inv_mul]
  have hbcomm : b * ι Q m = ι Q m * b := by simpa [b] using hcomm_inv
  calc a * ι Q m = a * ι Q m * (b * a) := by rw [hba, mul_one]
    _ = a * (ι Q m * b) * a := by simp only [mul_assoc]
    _ = a * (b * ι Q m) * a := by rw [hbcomm]
    _ = (a * b) * ι Q m * a := by simp only [mul_assoc]
    _ = ι Q m * a := by rw [hab, one_mul]

private lemma upperTri_toQuadraticMap {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    {n : ℕ} (b : Module.Basis (Fin n) R L) (Q : QuadraticForm R L) :
    let B : LinearMap.BilinForm R L :=
      Matrix.toBilin b (Matrix.of fun i j : Fin n =>
        if i = j then -Q (b i) else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0)
    B.toQuadraticMap = 0 - Q := by
  intro B
  have hsumQ : ∀ (s : Finset (Fin n)) (c : Fin n → R),
      Q (∑ i ∈ s, c i • b i) =
        ∑ i ∈ s, c i * c i * Q (b i) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0 := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hadd : Q (c a • b a + ∑ i ∈ s, c i • b i) =
          Q (c a • b a) + Q (∑ i ∈ s, c i • b i) +
            QuadraticMap.polar Q (c a • b a) (∑ i ∈ s, c i • b i) := by
        simp [QuadraticMap.polar]
      rw [hadd, ih, Q.map_smul, smul_eq_mul, Finset.sum_insert ha, Finset.sum_insert ha]
      have hpol : QuadraticMap.polar Q (c a • b a) (∑ i ∈ s, c i • b i) =
          ∑ i ∈ s, c a * c i * QuadraticMap.polar Q (b a) (b i) := by
        change Q.polarBilin (c a • b a) (∑ i ∈ s, c i • b i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [QuadraticMap.polarBilin_apply_apply]; ring
      rw [hpol]
      have hsplit :
          (∑ j ∈ insert a s, if a < j then c a * c j * QuadraticMap.polar Q (b a) (b j) else 0) +
          (∑ i ∈ s, ∑ j ∈ insert a s,
            if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0) =
          (∑ i ∈ s, c a * c i * QuadraticMap.polar Q (b a) (b i)) +
          (∑ i ∈ s, ∑ j ∈ s,
            if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0) := by
        rw [Finset.sum_insert ha, if_neg (lt_irrefl a), zero_add]
        simp_rw [Finset.sum_insert ha]
        rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), zero_add,
            QuadraticMap.polar_comm Q (b i) (b a), mul_comm (c i) (c a)]
        · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt, add_zero]
      calc c a * c a * Q (b a) +
              (∑ i ∈ s, c i * c i * Q (b i) +
                ∑ i ∈ s, ∑ j ∈ s,
                  if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0) +
              ∑ i ∈ s, c a * c i * QuadraticMap.polar Q (b a) (b i)
          = (c a * c a * Q (b a) + ∑ i ∈ s, c i * c i * Q (b i)) +
              ((∑ i ∈ s, c a * c i * QuadraticMap.polar Q (b a) (b i)) +
                ∑ i ∈ s, ∑ j ∈ s,
                  if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0) := by
              abel
        _ = (c a * c a * Q (b a) + ∑ i ∈ s, c i * c i * Q (b i)) +
              ((∑ j ∈ insert a s,
                  if a < j then c a * c j * QuadraticMap.polar Q (b a) (b j) else 0) +
                ∑ i ∈ s, ∑ j ∈ insert a s,
                  if i < j then c i * c j * QuadraticMap.polar Q (b i) (b j) else 0) := by
              rw [hsplit]
  ext x
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, zero_sub]
  change B x x = -Q x
  have hx := (b.sum_repr x).symm
  conv_rhs => rw [hx]
  rw [hsumQ Finset.univ (fun i => b.repr x i)]
  have hB : B x x =
      ∑ i : Fin n, ∑ j : Fin n,
        b.repr x i * (if i = j then -Q (b i)
          else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0) * b.repr x j := by
    conv_lhs => rw [hx]
    simp only [B, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb : (Matrix.toBilin b (Matrix.of fun i j : Fin n =>
        if i = j then -Q (b i) else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0))
        (b i) (b j) =
        if i = j then -Q (b i) else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0 := by
      simp only [Matrix.toBilin_apply, Matrix.of_apply, Module.Basis.repr_self,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    rw [hb]; ring
  rw [hB]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n,
        b.repr x i * (if i = j then -Q (b i)
          else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0) * b.repr x j) =
      -(b.repr x i * b.repr x i * Q (b i)) +
      -(∑ j : Fin n, if i < j then b.repr x i * b.repr x j * QuadraticMap.polar Q (b i) (b j) else 0) := by
    intro i
    rw [← Finset.sum_neg_distrib]
    have hsplit : ∀ j : Fin n,
        b.repr x i * (if i = j then -Q (b i)
          else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0) * b.repr x j =
        (if i = j then -(b.repr x i * b.repr x j * Q (b i)) else 0) +
        -(if i < j then b.repr x i * b.repr x j * QuadraticMap.polar Q (b i) (b j) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp; ring
      · by_cases hlt : i < j
        · simp [hij, hlt]; ring
        · simp [hij, hlt]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_add]

private lemma basis_exterior_empty {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (b : Module.Basis (Fin n) R L) :
    b.ExteriorAlgebra (∅ : Finset (Fin n)) = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (n := 0) Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]

private lemma basis_exterior_singleton {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (b : Module.Basis (Fin n) R L) (a : Fin n) :
    b.ExteriorAlgebra {a} = ι (0 : QuadraticForm R L) (b a) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (n := 1) (Finset.card_singleton a)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply]
  have hmem : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton a)) 0 ∈ ({a} : Finset (Fin n)) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (Finset.card_singleton a)) _).mp ⟨0, rfl⟩
  rw [Finset.mem_singleton.mp hmem]

private lemma contractLeft_basis_exterior {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (b : Module.Basis (Fin n) R L) (i : Fin n) :
    ∀ s : Finset (Fin n),
      (i ∉ s → contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i) (b.ExteriorAlgebra s) = 0) ∧
      (i ∈ s → ∃ u : ℤˣ,
        contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i) (b.ExteriorAlgebra s) =
          u • b.ExteriorAlgebra (s.erase i)) := by
  intro s
  induction hcard : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    exact ⟨fun _ => by rw [basis_exterior_empty, contractLeft_one],
      fun h => (Finset.notMem_empty i h).elim⟩
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin n := s.min' hne
    have ha : a ∈ s := Finset.min'_mem s hne
    let t : Finset (Fin n) := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    have htc : t.card = k := by
      rw [Finset.card_erase_of_mem ha, hcard]; omega
    let sa : Set.powersetCard (Fin n) 1 := ⟨{a}, Finset.card_singleton a⟩
    let st : Set.powersetCard (Fin n) k := ⟨t, htc⟩
    have hdisj : Disjoint sa.val st.val := by simp [sa, st, hat]
    have hdu : (Set.powersetCard.disjUnion hdisj).val = s := by
      ext x
      simp only [Set.powersetCard.disjUnion, sa, st, Finset.mem_disjUnion, Finset.mem_singleton,
        t, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact ha
        · exact hx
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxa, hx⟩
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint b sa st hdisj
    have hba : b.ExteriorAlgebra sa = ι (0 : QuadraticForm R L) (b a) :=
      basis_exterior_singleton b a
    set p : ℤˣ := (Set.powersetCard.permOfDisjoint hdisj).sign
    have hs_eq : b.ExteriorAlgebra s =
        p • (ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra t) := by
      have hm' : ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra t =
          p • b.ExteriorAlgebra s := by
        rw [← hba]
        exact hmul.trans (by rw [hdu])
      rw [hm', smul_smul]
      have hp2 : p * p = 1 := by
        rcases Int.units_eq_one_or p with h | h <;> simp [h]
      rw [hp2, one_smul]
    have hIHt := ih t htc
    have hcoord_a : b.coord i (b a) = if i = a then 1 else 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hia : i = a <;> simp [hia]
    constructor
    · intro hi
      have hia : i ≠ a := fun h => hi (h ▸ ha)
      have hit : i ∉ t := fun h => hi (Finset.mem_of_mem_erase h)
      have hbase : contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i)
          (ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra t) = 0 := by
        rw [contractLeft_ι_mul, hcoord_a, if_neg hia, zero_smul, hIHt.1 hit, mul_zero, sub_self]
      rw [hs_eq]
      rcases Int.units_eq_one_or p with hp | hp <;> simp [hp, hbase]
    · intro hi
      by_cases hia : i = a
      · subst hia
        refine ⟨p, ?_⟩
        have hbase : contractLeft (Q := (0 : QuadraticForm R L)) (b.coord a)
            (ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra t) = b.ExteriorAlgebra t := by
          rw [contractLeft_ι_mul, hcoord_a, if_pos rfl, one_smul, hIHt.1 hat, mul_zero, sub_zero]
        have hbt : b.ExteriorAlgebra t = b.ExteriorAlgebra (s.erase a) := rfl
        rw [hs_eq]
        rcases Int.units_eq_one_or p with hp | hp <;> simp [hp] <;> exact hbase
      · have hit : i ∈ t := Finset.mem_erase.mpr ⟨hia, hi⟩
        obtain ⟨v, hv⟩ := hIHt.2 hit
        have htc2 : (t.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem hit, htc]
        let st2 : Set.powersetCard (Fin n) (k - 1) := ⟨t.erase i, htc2⟩
        have hdisj2 : Disjoint sa.val st2.val := by simp [sa, st2, hat]
        have hdu2 : (Set.powersetCard.disjUnion hdisj2).val = s.erase i := by
          ext x
          simp only [Set.powersetCard.disjUnion, sa, st2, t, Finset.mem_disjUnion,
            Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxi, _, hxs⟩)
            · exact ⟨Ne.symm hia, ha⟩
            · exact ⟨hxi, hxs⟩
          · rintro ⟨hxi, hxs⟩
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hxi, hxa, hxs⟩
        have hmul2 := ExteriorAlgebra.basis_mul_of_disjoint b sa st2 hdisj2
        set q : ℤˣ := (Set.powersetCard.permOfDisjoint hdisj2).sign
        have hm2' : ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra (t.erase i) =
            q • b.ExteriorAlgebra (s.erase i) := by
          rw [← hba]
          exact hmul2.trans (by rw [hdu2])
        refine ⟨-(p * v * q), ?_⟩
        have hbase : contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i)
            (ι (0 : QuadraticForm R L) (b a) * b.ExteriorAlgebra t) =
            -(v * q) • b.ExteriorAlgebra (s.erase i) := by
          rw [contractLeft_ι_mul, hcoord_a, if_neg hia, zero_smul, zero_sub, hv]
          rcases Int.units_eq_one_or v with hv1 | hv1 <;>
            rcases Int.units_eq_one_or q with hq1 | hq1 <;>
            simp [hv1, hq1, hm2']
        rw [hs_eq]
        rcases Int.units_eq_one_or p with hp | hp <;>
          rcases Int.units_eq_one_or v with hv1 | hv1 <;>
          rcases Int.units_eq_one_or q with hq1 | hq1 <;>
          simp [hp, hv1, hq1, hbase]

private lemma eq_algebraMap_of_forall_contractLeft_zero {R L : Type} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (b : Module.Basis (Fin n) R L) (x : ExteriorAlgebra R L)
    (hx : ∀ d : Module.Dual R L, contractLeft (Q := (0 : QuadraticForm R L)) d x = 0) :
    ∃ r : R, x = algebraMap R (ExteriorAlgebra R L) r := by
  let B := b.ExteriorAlgebra
  have hzero : ∀ s : Finset (Fin n), s.Nonempty → B.repr x s = 0 := by
    intro s hs
    obtain ⟨i, hi⟩ := hs
    have hd := hx (b.coord i)
    rw [← B.sum_repr x, map_sum] at hd
    have hcoeff := congrArg (fun y => B.repr y (s.erase i)) hd
    simp only [map_zero, Finsupp.zero_apply, map_sum, map_smul] at hcoeff
    have hterm : ∀ t : Finset (Fin n),
        B.repr x t * B.repr (contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i) (B t))
          (s.erase i) =
        if t = s then
          B.repr x s * B.repr (contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i) (B s))
            (s.erase i)
        else 0 := by
      intro t
      by_cases hts : t = s
      · subst hts; simp
      · rw [if_neg hts]
        by_cases hit : i ∈ t
        · obtain ⟨u, hu⟩ := (contractLeft_basis_exterior b i t).2 hit
          have hne : t.erase i ≠ s.erase i := by
            intro heq
            apply hts
            rw [← Finset.insert_erase hit, heq, Finset.insert_erase hi]
          rcases Int.units_eq_one_or u with h1 | h1
          · rw [hu, h1, one_smul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
          · rw [hu, h1, show (-1 : ℤˣ) • B (t.erase i) = -B (t.erase i) by simp,
              map_neg, Finsupp.neg_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hne.symm, neg_zero, mul_zero]
        · rw [(contractLeft_basis_exterior b i t).1 hit, map_zero, Finsupp.zero_apply, mul_zero]
    rw [Finsupp.finsetSum_apply] at hcoeff
    have hcoeff' : ∑ t : Finset (Fin n),
        B.repr x t * B.repr (contractLeft (Q := (0 : QuadraticForm R L)) (b.coord i) (B t))
          (s.erase i) = 0 := by
      rw [← hcoeff]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun t _ => hterm t] at hcoeff'
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ s)] at hcoeff'
    clear hcoeff
    have hcoeff := hcoeff'
    obtain ⟨u, hu⟩ := (contractLeft_basis_exterior b i s).2 hi
    rcases Int.units_eq_one_or u with h1 | h1
    · rw [hu, h1, one_smul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hcoeff
      exact hcoeff
    · rw [hu, h1, show (-1 : ℤˣ) • B (s.erase i) = -B (s.erase i) by simp,
        map_neg, Finsupp.neg_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_neg, mul_one, neg_eq_zero] at hcoeff
      exact hcoeff
  refine ⟨B.repr x ∅, ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  have hsingle : (∑ s : Finset (Fin n), B.repr x s • B s) = B.repr x ∅ • B ∅ := by
    refine Finset.sum_eq_single ∅ ?_ (by simp)
    intro s _ hne
    rw [hzero s (Finset.nonempty_iff_ne_empty.mpr hne), zero_smul]
  rw [hsingle, show B ∅ = 1 from basis_exterior_empty b, Algebra.algebraMap_eq_smul_one]

private lemma det_regular_of_mulVec_injective {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R)
    (hinj : ∀ v : Fin n → R, M.mulVec v = 0 → v = 0) :
    ∀ r : R, M.det * r = 0 → r = 0 := by
  intro r hr
  by_contra hne
  let P : ℕ → Prop := fun k => ∃ (f g : Fin k ↪ Fin n), r * (M.submatrix f g).det ≠ 0
  have hP0 : P 0 := ⟨⟨Fin.elim0, fun a => a.elim0⟩, ⟨Fin.elim0, fun a => a.elim0⟩, by simpa⟩
  have hPn : ¬ P n := by
    rintro ⟨f, g, hfg⟩
    have hf : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
    have hg : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
    let ef : Equiv.Perm (Fin n) := Equiv.ofBijective f hf
    let eg : Equiv.Perm (Fin n) := Equiv.ofBijective g hg
    have hdet : (M.submatrix f g).det = (Equiv.Perm.sign ef * Equiv.Perm.sign eg : ℤˣ) • M.det := by
      have hsub : M.submatrix f g = (M.submatrix id eg).submatrix ef id := rfl
      rw [hsub, Matrix.det_permute, Matrix.det_permute']
      simp [Units.smul_def, zsmul_eq_mul, mul_assoc]
    rw [hdet, mul_smul_comm] at hfg
    have hr' : r * M.det = 0 := by rw [mul_comm]; exact hr
    rw [hr', smul_zero] at hfg
    exact hfg rfl
  have hex : ∃ k < n, P k ∧ ¬ P (k + 1) := by
    by_contra hall
    push Not at hall
    have hacc : ∀ k ≤ n, P k := by
      intro k hk
      induction k with
      | zero => exact hP0
      | succ k ih => exact hall k (by omega) (ih (by omega))
    exact hPn (hacc n le_rfl)
  obtain ⟨k, hkn, ⟨f, g, hfg⟩, hnext⟩ := hex
  have hcard_lt : (Finset.univ.image g).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    exact hkn
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hj₀' : ∀ p : Fin k, g p ≠ j₀ := by
    intro p hp
    apply hj₀
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩
  let g' : Fin (k + 1) ↪ Fin n :=
    ⟨Fin.snoc g j₀, fun a b hab => by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hj₀' b' hab.symm).elim
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact (hj₀' a' hab).elim
        | cast b' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (g.injective hab)⟩
  let N : Fin n → Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    fun m => M.submatrix (Fin.snoc f m) g'
  let c : Fin (k + 1) → R := fun p => (N j₀).adjugate p (Fin.last k)
  have hc_indep : ∀ m : Fin n, ∀ p : Fin (k + 1), (N m).adjugate p (Fin.last k) = c p := by
    intro m p
    simp only [c, Matrix.adjugate_apply]
    congr 1
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi; simp
    · simp only [Matrix.updateRow_ne hi, N, Matrix.submatrix_apply]
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp [Fin.snoc_castSucc]
  let v : Fin n → R := fun j => ∑ p : Fin (k + 1), if g' p = j then r * c p else 0
  have hv_apply : ∀ p : Fin (k + 1), v (g' p) = r * c p := by
    intro p
    simp [v, g'.injective.eq_iff]
  have hMv : M.mulVec v = 0 := by
    ext m
    change ∑ j : Fin n, M m j * v j = 0
    have hsum : ∑ j : Fin n, M m j * v j =
        ∑ p : Fin (k + 1), M m (g' p) * (r * c p) := by
      simp_rw [v, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp
    rw [hsum]
    have hdet_eq : ∑ p : Fin (k + 1), M m (g' p) * (r * c p) = r * (N m).det := by
      have hm : (N m * (N m).adjugate) (Fin.last k) (Fin.last k) = (N m).det := by
        rw [Matrix.mul_adjugate]; simp
      rw [← hm, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hc_indep m p]
      simp only [N, Matrix.submatrix_apply, Fin.snoc_last]
      ring
    rw [hdet_eq]
    by_cases hmf : ∃ i : Fin k, f i = m
    · obtain ⟨i, rfl⟩ := hmf
      have hzero : (N (f i)).det = 0 :=
        Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last k) (Fin.castSucc_ne_last i)
          (by ext p; simp [N, Fin.snoc_castSucc, Fin.snoc_last])
      rw [hzero, mul_zero]
    · push Not at hmf
      let f' : Fin (k + 1) ↪ Fin n :=
        ⟨Fin.snoc f m, fun a b hab => by
          induction a using Fin.lastCases with
          | last =>
            induction b using Fin.lastCases with
            | last => rfl
            | cast b' =>
              rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hmf b' hab.symm).elim
          | cast a' =>
            induction b using Fin.lastCases with
            | last =>
              rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
              exact (hmf a' hab).elim
            | cast b' =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (f.injective hab)⟩
      by_contra hne0
      exact hnext ⟨f', g', hne0⟩
  have hv0 : v = 0 := hinj v hMv
  have hclast : c (Fin.last k) = (M.submatrix f g).det := by
    simp only [c, Matrix.adjugate_apply]
    have hsub := Matrix.det_succ_row ((N j₀).updateRow (Fin.last k) (Pi.single (Fin.last k) 1))
      (Fin.last k)
    rw [hsub, Finset.sum_eq_single (Fin.last k)]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, Fin.val_last]
      have hsign : (-1 : R) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last,
        Matrix.updateRow_ne (Fin.castSucc_ne_last i), N, Fin.snoc_castSucc]
      change M (f i) (Fin.snoc (α := fun _ => Fin n) g j₀ j.castSucc) = M (f i) (g j)
      exact congrArg (M (f i)) (Fin.snoc_castSucc (α := fun _ => Fin n) j₀ g j)
    · intro j _ hj
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
    · simp
  have hvlast := congrFun hv0 (g' (Fin.last k))
  rw [hv_apply (Fin.last k), hclast] at hvlast
  exact hfg hvlast

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_13675.main := by
  intro R _ L _ _ _ _ Q h2 hQ Trd hTrd_symm hTrd_rev hTrd_nondeg δ hδ
  dsimp only
  set ψ : LinearMap.BilinForm R (CliffordAlgebra Q) :=
    LinearMap.mk₂ R
      (fun x y => Trd (x * (δ : CliffordAlgebra Q) * CliffordAlgebra.reverse y))
      (fun x₁ x₂ y => by simp [add_mul, map_add])
      (fun r x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add, map_add])
      (fun r x y => by simp [map_smul])
  have hAlt : ψ.IsAlt := by
    intro x
    change Trd (x * (δ : CliffordAlgebra Q) * reverse x) = 0
    have hneg : Trd (x * (δ : CliffordAlgebra Q) * reverse x) =
        -Trd (x * (δ : CliffordAlgebra Q) * reverse x) := by
      calc Trd (x * (δ : CliffordAlgebra Q) * reverse x)
          = Trd (reverse (x * (δ : CliffordAlgebra Q) * reverse x)) := (hTrd_rev _).symm
        _ = Trd (x * (reverse (δ : CliffordAlgebra Q) * reverse x)) := by
              simp [reverse.map_mul, reverse_reverse, mul_assoc]
        _ = Trd (-(x * (δ : CliffordAlgebra Q) * reverse x)) := by
              rw [hδ, neg_mul, mul_neg, mul_assoc]
        _ = -Trd (x * (δ : CliffordAlgebra Q) * reverse x) := map_neg _ _
    have h2z : 2 * Trd (x * (δ : CliffordAlgebra Q) * reverse x) = 0 := by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hneg
    exact h2 _ h2z
  have hSepL : ψ.SeparatingLeft := by
    intro x hx
    have hxd : x * (δ : CliffordAlgebra Q) = 0 := by
      refine hTrd_nondeg _ fun y => ?_
      have := hx (reverse y)
      simpa [ψ, reverse_reverse] using this
    have := congrArg (fun z => z * (↑δ⁻¹ : CliffordAlgebra Q)) hxd
    simpa [mul_assoc] using this
  have hNondeg : ψ.Nondegenerate :=
    ⟨hSepL, fun y hy => hSepL y fun x => (hAlt.eq_iff).mpr (hy x)⟩
  have hBij :
      Function.Bijective
        (LinearMap.mk₂ R (fun x y => Trd (x * y))
          (fun x₁ x₂ y => by simp [add_mul, map_add])
          (fun r x y => by simp)
          (fun x y₁ y₂ => by simp [mul_add, map_add])
          (fun r x y => by simp)) →
      Function.Bijective ψ := by
    intro hB
    refine ⟨fun x₁ x₂ h => ?_, fun φ => ?_⟩
    · have h0 : ψ (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have hx0 : x₁ - x₂ = 0 := hSepL (x₁ - x₂) fun y => by
        have := congrArg (fun f => f y) h0; simpa using this
      exact sub_eq_zero.mp hx0
    · obtain ⟨z, hz⟩ := hB.2 (φ.comp reverse)
      refine ⟨z * (↑δ⁻¹ : CliffordAlgebra Q), ?_⟩
      ext y
      have := congrArg (fun f => f (reverse y)) hz
      simpa [ψ, mul_assoc, reverse_reverse] using this
  refine ⟨hAlt, hNondeg, hBij, ?_⟩
  intro g hge hfwd hinv
  let b0 := Module.Free.chooseBasis R L
  let n := Fintype.card (Module.Free.ChooseBasisIndex R L)
  let eFin : Module.Free.ChooseBasisIndex R L ≃ Fin n := Fintype.equivFin _
  let b : Module.Basis (Fin n) R L := b0.reindex eFin
  let Bmat : LinearMap.BilinForm R L :=
    Matrix.toBilin b (Matrix.of fun i j : Fin n =>
      if i = j then -Q (b i) else if i < j then -QuadraticMap.polar Q (b i) (b j) else 0)
  have hBmat : Bmat.toQuadraticMap = 0 - Q := upperTri_toQuadraticMap b Q
  have hmem_even_of_involute : ∀ x : CliffordAlgebra Q, involute x = x → x ∈ even Q := by
    intro x hix
    change x ∈ evenOdd Q 0
    have hsup : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
      rw [(evenOdd_isCompl Q).sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hsup
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsup
    have hi0 : involute x₀ = x₀ := involute_eq_of_mem_even hx₀
    have hi1 : involute x₁ = -x₁ := involute_eq_of_mem_odd hx₁
    rw [map_add, hi0, hi1] at hix
    have h2x1 : (2 : R) • x₁ = 0 := by
      rw [two_smul]
      have hsub := sub_eq_zero.mpr hix
      have hneg : -(x₁ + x₁) = 0 := by
        calc -(x₁ + x₁) = x₀ + -x₁ - (x₀ + x₁) := by abel
          _ = 0 := hsub
      exact neg_eq_zero.mp hneg
    have hsmul_ext : (2 : R) • changeForm hBmat x₁ = 0 := by rw [← map_smul, h2x1, map_zero]
    have hx10 : x₁ = 0 := by
      apply (changeFormEquiv hBmat).injective
      apply b.ExteriorAlgebra.repr.injective
      ext s
      have := congrArg (fun y => b.ExteriorAlgebra.repr y s) hsmul_ext
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at this
      simpa using h2 _ this
    rw [hx10, add_zero]
    exact hx₀
  by_cases hR : Subsingleton R
  · have hsubE : Subsingleton (ExteriorAlgebra R L) := Module.subsingleton R _
    have hsubC : Subsingleton (CliffordAlgebra Q) :=
      @Equiv.subsingleton _ _ (changeFormEquiv hBmat).toEquiv hsubE
    exact ⟨1, hsubC.elim _ _, fun _ _ => hR.elim _ _⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have htoExt : ∀ z : CliffordAlgebra Q, z ∈ even Q →
      (∀ m : L, z * ι Q m = ι Q m * z) → ∃ r : R, z = algebraMap R (CliffordAlgebra Q) r := by
    intro z hz hcomm
    have hinv_z : involute z = z := involute_eq_of_mem_even hz
    have hpol0 : ∀ m : L, contractLeft (Q.polarBilin m) z = 0 := by
      intro m
      rw [← ι_mul_sub_involute_mul_ι Q m z, hinv_z, hcomm m, sub_self]
    let M : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix b b.dualBasis Q.polarBilin
    have hMinj : ∀ v : Fin n → R, M.mulVec v = 0 → v = 0 := by
      intro v hv
      let x : L := b.repr.symm (Finsupp.equivFunOnFinite.symm v)
      have hrepr : (b.repr x : Fin n → R) = v := by
        ext j; simp [x]
      have hMx : b.dualBasis.repr (Q.polarBilin x) = 0 := by
        ext j
        have := congrFun hv j
        rw [← hrepr, LinearMap.toMatrix_mulVec_repr] at this
        simpa [M] using this
      have hpx : Q.polarBilin x = 0 := b.dualBasis.repr.injective (by simpa using hMx)
      have hx0 : x = 0 := hQ.1 x fun y => by simp [hpx]
      rw [← hrepr, hx0]
      simp
    have hdet_reg := det_regular_of_mulVec_injective M hMinj
    have hAll0 : ∀ d : Module.Dual R L, contractLeft d z = 0 := by
      intro d
      have hdet_mem : M.det • d ∈ LinearMap.range Q.polarBilin := by
        let w : Fin n → R := M.adjugate.mulVec (b.dualBasis.repr d)
        refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm w), ?_⟩
        apply b.dualBasis.repr.injective
        ext j
        have hMw : M.mulVec w = M.det • (b.dualBasis.repr d : Fin n → R) := by
          change M.mulVec (M.adjugate.mulVec (b.dualBasis.repr d)) = _
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        have := congrFun hMw j
        have hwr : (b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm w)) : Fin n → R) = w := by
          ext i; simp
        rw [← hwr, LinearMap.toMatrix_mulVec_repr] at this
        simpa [M, map_smul] using this
      obtain ⟨m, hm⟩ := hdet_mem
      have hsmul : M.det • contractLeft d z = 0 := by
        rw [← LinearMap.smul_apply, ← map_smul, ← hm, hpol0 m]
      have hsmul_ext : M.det • changeForm hBmat (contractLeft d z) = 0 := by
        rw [← map_smul, hsmul, map_zero]
      have hcz0 : changeForm hBmat (contractLeft d z) = 0 := by
        apply b.ExteriorAlgebra.repr.injective
        ext s
        have := congrArg (fun y => b.ExteriorAlgebra.repr y s) hsmul_ext
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at this
        simpa using hdet_reg _ this
      exact (changeFormEquiv hBmat).injective (by simpa using hcz0)
    have hExt0 : ∀ d : Module.Dual R L,
        contractLeft (Q := (0 : QuadraticForm R L)) d (changeForm hBmat z) = 0 := by
      intro d
      rw [← changeForm_contractLeft hBmat d z, hAll0 d, map_zero]
    obtain ⟨r, hr⟩ := eq_algebraMap_of_forall_contractLeft_zero b (changeForm hBmat z) hExt0
    refine ⟨r, (changeFormEquiv hBmat).injective ?_⟩
    simpa [changeForm_algebraMap] using hr
  have hrev_even : reverse (g : CliffordAlgebra Q) ∈ even Q := by
    change reverse (g : CliffordAlgebra Q) ∈ evenOdd Q 0
    rw [reverse_mem_evenOdd_iff]; exact hge
  have hprod_even : reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) ∈ even Q :=
    (even Q).mul_mem hrev_even hge
  obtain ⟨r, hr⟩ := htoExt _ hprod_even (reverse_mul_comm_ι_of_conj Q g hfwd)
  have hg_inv_even : (↑g⁻¹ : CliffordAlgebra Q) ∈ even Q := by
    refine hmem_even_of_involute _ ?_
    have hi_g : involute (g : CliffordAlgebra Q) = (g : CliffordAlgebra Q) :=
      involute_eq_of_mem_even hge
    calc involute (↑g⁻¹ : CliffordAlgebra Q)
        = involute (↑g⁻¹ : CliffordAlgebra Q) * ((g : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q)) := by
            rw [Units.mul_inv, mul_one]
      _ = (involute (↑g⁻¹ : CliffordAlgebra Q) * involute (g : CliffordAlgebra Q)) *
            (↑g⁻¹ : CliffordAlgebra Q) := by rw [← mul_assoc, hi_g]
      _ = involute ((↑g⁻¹ : CliffordAlgebra Q) * (g : CliffordAlgebra Q)) *
            (↑g⁻¹ : CliffordAlgebra Q) := by rw [← map_mul]
      _ = (↑g⁻¹ : CliffordAlgebra Q) := by rw [Units.inv_mul, map_one, one_mul]
  have hrev_inv_even : reverse (↑g⁻¹ : CliffordAlgebra Q) ∈ even Q := by
    change reverse (↑g⁻¹ : CliffordAlgebra Q) ∈ evenOdd Q 0
    rw [reverse_mem_evenOdd_iff]; exact hg_inv_even
  have hprod_inv_even : reverse (↑g⁻¹ : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q) ∈ even Q :=
    (even Q).mul_mem hrev_inv_even hg_inv_even
  obtain ⟨s, hs⟩ := htoExt _ hprod_inv_even (reverse_mul_comm_ι_of_conj Q g⁻¹ (by simpa using hinv))
  have h_alg_inj : Function.Injective (algebraMap R (CliffordAlgebra Q)) := by
    intro a₁ a₂ ha
    have h1 := congrArg (fun y => b.ExteriorAlgebra.repr (changeForm hBmat y) ∅) ha
    simpa [changeForm_algebraMap, Algebra.algebraMap_eq_smul_one,
      ← basis_exterior_empty b] using h1
  have hrs : r * s = 1 := by
    apply h_alg_inj
    rw [map_mul, map_one]
    calc algebraMap R (CliffordAlgebra Q) r * algebraMap R (CliffordAlgebra Q) s
        = (reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q)) *
            algebraMap R (CliffordAlgebra Q) s := by rw [hr]
      _ = reverse (g : CliffordAlgebra Q) *
            (algebraMap R (CliffordAlgebra Q) s * (g : CliffordAlgebra Q)) := by
            rw [mul_assoc, Algebra.commutes]
      _ = reverse (g : CliffordAlgebra Q) *
            ((reverse (↑g⁻¹ : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q)) *
              (g : CliffordAlgebra Q)) := by rw [hs]
      _ = reverse (g : CliffordAlgebra Q) * reverse (↑g⁻¹ : CliffordAlgebra Q) := by
            rw [mul_assoc, Units.inv_mul, mul_one]
      _ = 1 := by rw [← reverse.map_mul, Units.inv_mul, reverse.map_one]
  let ν : Rˣ := ⟨r, s, hrs, mul_comm r s ▸ hrs⟩
  refine ⟨ν, hr, fun x y => ?_⟩
  have hrev_g : reverse (g : CliffordAlgebra Q) =
      algebraMap R (CliffordAlgebra Q) (ν : R) * (↑g⁻¹ : CliffordAlgebra Q) := by
    calc reverse (g : CliffordAlgebra Q)
        = reverse (g : CliffordAlgebra Q) * ((g : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q)) := by
            rw [Units.mul_inv, mul_one]
      _ = (reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q)) * (↑g⁻¹ : CliffordAlgebra Q) := by
            rw [mul_assoc]
      _ = algebraMap R (CliffordAlgebra Q) (ν : R) * (↑g⁻¹ : CliffordAlgebra Q) := by
            rw [hr]
  change Trd (((g : CliffordAlgebra Q) * x) * (δ : CliffordAlgebra Q) *
      reverse ((g : CliffordAlgebra Q) * y)) =
    (ν : R) * Trd (x * (δ : CliffordAlgebra Q) * reverse y)
  rw [reverse.map_mul, hrev_g]
  calc Trd (((g : CliffordAlgebra Q) * x) * (δ : CliffordAlgebra Q) *
          (reverse y * (algebraMap R (CliffordAlgebra Q) (ν : R) * (↑g⁻¹ : CliffordAlgebra Q))))
      = Trd (algebraMap R (CliffordAlgebra Q) (ν : R) *
          ((g : CliffordAlgebra Q) * (x * (δ : CliffordAlgebra Q) * reverse y) *
            (↑g⁻¹ : CliffordAlgebra Q))) := by
            congr 1
            have hc := fun z : CliffordAlgebra Q => Algebra.commutes (ν : R) z
            calc (g : CliffordAlgebra Q) * x * (δ : CliffordAlgebra Q) *
                    (reverse y * (algebraMap R (CliffordAlgebra Q) (ν : R) *
                      (↑g⁻¹ : CliffordAlgebra Q)))
                = (g : CliffordAlgebra Q) * x * (δ : CliffordAlgebra Q) *
                    (algebraMap R (CliffordAlgebra Q) (ν : R) * reverse y) *
                    (↑g⁻¹ : CliffordAlgebra Q) := by
                      rw [← mul_assoc (reverse y), ← hc (reverse y)]; simp only [mul_assoc]
              _ = ((g : CliffordAlgebra Q) * x * (δ : CliffordAlgebra Q)) *
                    algebraMap R (CliffordAlgebra Q) (ν : R) * reverse y *
                    (↑g⁻¹ : CliffordAlgebra Q) := by simp only [mul_assoc]
              _ = algebraMap R (CliffordAlgebra Q) (ν : R) *
                    ((g : CliffordAlgebra Q) * x * (δ : CliffordAlgebra Q)) * reverse y *
                    (↑g⁻¹ : CliffordAlgebra Q) := by rw [← hc]
              _ = algebraMap R (CliffordAlgebra Q) (ν : R) *
                    ((g : CliffordAlgebra Q) * (x * (δ : CliffordAlgebra Q) * reverse y) *
                      (↑g⁻¹ : CliffordAlgebra Q)) := by simp only [mul_assoc]
    _ = (ν : R) * Trd ((g : CliffordAlgebra Q) * (x * (δ : CliffordAlgebra Q) * reverse y) *
          (↑g⁻¹ : CliffordAlgebra Q)) := by
            rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    _ = (ν : R) * Trd ((↑g⁻¹ : CliffordAlgebra Q) *
          ((g : CliffordAlgebra Q) * (x * (δ : CliffordAlgebra Q) * reverse y))) := by
            rw [hTrd_symm]
    _ = (ν : R) * Trd (x * (δ : CliffordAlgebra Q) * reverse y) := by
            simp only [← mul_assoc, Units.inv_mul, one_mul]
