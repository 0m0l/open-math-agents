import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1

/-! Finite exceptional positive translations for the wide positive branch of Erdős 963. -/
-- Credit: @seionwon
namespace OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1_H2_R1

open Finset

private theorem affine_singleton (f : ℕ → ℕ) (i : ℕ) : (∀ T W : Finset ℕ, T ⊆ {i} → W ⊆ {i} → T.card = W.card → (∑ i ∈ T, f i) = (∑ i ∈ W, f i) → T = W) := by
  intro U V hu hv hc _
  rcases Finset.subset_singleton_iff.mp hu with h | h <;>
    rcases Finset.subset_singleton_iff.mp hv with j | j <;> simp_all

private theorem class_sum (f : ℕ → ℕ) (b : ℕ) (T : Finset ℕ)
    (h : ∀ i ∈ T, f i % 2 = b) :
    (∑ i ∈ T, f i) = 2 * (∑ i ∈ T, f i / 2) + T.card * b := by
  calc
    _ = ∑ i ∈ T, (2 * (f i / 2) + b) := Finset.sum_congr rfl fun i hi => by
      have := h i hi
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

private theorem affine_lift (f : ℕ → ℕ) (b : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, f i % 2 = b) (ha : (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, (fun i => f i / 2) i) = (∑ i ∈ W, (fun i => f i / 2) i) → T = W)) :
    (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, f i) = (∑ i ∈ W, f i) → T = W) := by
  intro U V hU hV hc hs
  have h1 := class_sum f b U (fun i hi => h i (hU hi))
  have h2 := class_sum f b V (fun i hi => h i (hV hi))
  rw [hc] at h1
  apply ha U V hU hV hc
  change (∑ i ∈ U, f i / 2) = ∑ i ∈ V, f i / 2
  omega

private theorem affine_insert (f : ℕ → ℕ) (b y : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, f i % 2 = b) (hy : f y % 2 ≠ b)
    (ha : (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, (fun i => f i / 2) i) = (∑ i ∈ W, (fun i => f i / 2) i) → T = W)) :
    (∀ T W : Finset ℕ, T ⊆ (insert y S) → W ⊆ (insert y S) → T.card = W.card → (∑ i ∈ T, f i) = (∑ i ∈ W, f i) → T = W) := by
  have lift := affine_lift f b S h ha
  have eraseSubset (U : Finset ℕ) (hU : U ⊆ insert y S) : U.erase y ⊆ S := by
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    exact (Finset.mem_insert.mp (hU hmem)).resolve_left hne
  have subset (U : Finset ℕ) (hU : U ⊆ insert y S) (hyU : y ∉ U) : U ⊆ S := by
    simpa [Finset.erase_eq_of_notMem hyU] using eraseSubset U hU
  have different (U V : Finset ℕ) (hU : U ⊆ insert y S) (hV : V ⊆ insert y S)
      (hyU : y ∈ U) (hyV : y ∉ V) (hc : U.card = V.card)
      (hs : (∑ i ∈ U, f i) = ∑ i ∈ V, f i) : False := by
    have hu := class_sum f b (U.erase y) (fun i hi => h i (eraseSubset U hU hi))
    have hv := class_sum f b V (fun i hi => h i (subset V hV hyV hi))
    have hc' := Finset.card_erase_add_one hyU
    have hs' := Finset.sum_erase_add U f hyU
    have hb : b ≤ 1 := by
      by_contra! hn
      have : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := this
      have := h i (subset V hV hyV hi)
      omega
    interval_cases b <;> simp at hu hv hy <;> omega
  intro U V hU hV hc hs
  by_cases hyU : y ∈ U
  · by_cases hyV : y ∈ V
    · have eu := Finset.sum_erase_add U f hyU
      have ev := Finset.sum_erase_add V f hyV
      have cu := Finset.card_erase_add_one hyU
      have cv := Finset.card_erase_add_one hyV
      have e := lift (U.erase y) (V.erase y) (eraseSubset U hU) (eraseSubset V hV)
        (by omega) (by omega)
      simpa [Finset.insert_erase hyU, Finset.insert_erase hyV] using congrArg (insert y) e
    · exact (different U V hU hV hyU hyV hc hs).elim
  · by_cases hyV : y ∈ V
    · exact (different V U hV hU hyV hyU hc.symm hs.symm).elim
    · exact lift U V (subset U hU hyU) (subset V hV hyV) hc hs

private theorem affine_bounded (n : ℕ) :
    ∀ (k : ℕ) (f : ℕ → ℕ) (P : Finset ℕ), (∀ i ∈ P, f i ≤ n) →
      Set.InjOn f P → 2 ^ k ≤ P.card →
      ∃ S ⊆ P, S.card = k + 1 ∧ (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, f i) = (∑ i ∈ W, f i) → T = W) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k f P hmax hinj hcard
    cases k with
    | zero =>
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by simpa using hcard)
      exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, affine_singleton f i⟩
    | succ k =>
      have htwo : 1 < P.card := by
        have positive : 0 < 2 ^ k := pow_pos (by decide) _
        rw [pow_succ] at hcard
        omega
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp htwo
      have hdiff : f i ≠ f j := fun h => hne (hinj hi hj h)
      have hn : 0 < n := by
        have := hmax i hi
        have := hmax j hj
        omega
      let E := P.filter fun x => f x % 2 = 0
      let O := P.filter fun x => f x % 2 ≠ 0
      have hp : E.card + O.card = P.card := Finset.card_filter_add_card_filter_not _
      have chooseClass :
          ∃ (b : ℕ) (C D : Finset ℕ), C ⊆ P ∧ D ⊆ P ∧ D.card ≤ C.card ∧
            C.card + D.card = P.card ∧ (∀ x ∈ C, f x % 2 = b) ∧
            (∀ x ∈ D, f x % 2 ≠ b) := by
        by_cases h : O.card ≤ E.card
        · exact ⟨0, E, O, Finset.filter_subset _ _, Finset.filter_subset _ _, h, hp,
            fun _ hx => (Finset.mem_filter.mp hx).2, fun _ hx => (Finset.mem_filter.mp hx).2⟩
        · refine ⟨1, O, E, Finset.filter_subset _ _, Finset.filter_subset _ _, by omega,
            by omega, ?_, ?_⟩
          · intro x hx
            have := (Finset.mem_filter.mp (show x ∈ O from hx)).2
            omega
          · intro x hx
            have := (Finset.mem_filter.mp (show x ∈ E from hx)).2
            omega
      obtain ⟨b, C, D, hC, hD, hmajor, hsum, hcb, hdb⟩ := chooseClass
      have hsmall : n / 2 < n := by omega
      have hbound (x : ℕ) (hx : x ∈ C) : f x / 2 ≤ n / 2 := by
        have := hmax x (hC hx)
        omega
      have hj : Set.InjOn (fun x => f x / 2) C := by
        intro x hx z hz he
        have h1 := hcb x hx
        have h2 := hcb z hz
        exact hinj (hC hx) (hC hz) (by dsimp at he; omega)
      by_cases hnon : D.Nonempty
      · obtain ⟨y, hy⟩ := hnon
        have hsize : 2 ^ k ≤ C.card := by rw [pow_succ] at hcard; omega
        obtain ⟨S, hS, hlen, hsep⟩ := ih (n / 2) hsmall k _ C hbound hj hsize
        have hyS : y ∉ S := fun hyS => hdb y hy (hcb y (hS hyS))
        refine ⟨insert y S, Finset.insert_subset (hD hy) (hS.trans hC), ?_,
          affine_insert f b y S (fun x hx => hcb x (hS hx)) (hdb y hy) hsep⟩
        rw [Finset.card_insert_of_notMem hyS, hlen]
      · have hzero : D.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnon)
        have hsize : 2 ^ (k + 1) ≤ C.card := by omega
        obtain ⟨S, hS, hlen, hsep⟩ := ih (n / 2) hsmall (k + 1) _ C hbound hj hsize
        exact ⟨S, hS.trans hC, hlen, affine_lift f b S (fun x hx => hcb x (hS hx)) hsep⟩

/-- Any finite set of at least 2^k naturals has k+1 elements with distinct equal-size sums. -/
theorem affine_extract (k : ℕ) (P : Finset ℕ) (h : 2 ^ k ≤ P.card) :
    ∃ S ⊆ P, S.card = k + 1 ∧ (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, id i) = (∑ i ∈ W, id i) → T = W) :=
  affine_bounded (P.sup id) k id P (fun _ hi => Finset.le_sup hi) (fun _ _ _ _ e => e) h

/-- Unequal shifted sums can collide only at one explicit quotient per disjoint signed support. -/
theorem exceptional_shift (S : Finset ℕ) (haff : (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, id i) = (∑ i ∈ W, id i) → T = W)) (h : ℕ) (hh : 0 < h)
    (U V : Finset ℕ) (hU : U ⊆ S) (hV : V ⊆ S) (hne : U ≠ V)
    (hs : (∑ x ∈ U, (x + h)) = ∑ x ∈ V, (x + h)) :
    ∃ C D : Finset ℕ, C ⊆ S ∧ D ⊆ S ∧ Disjoint C D ∧ D.card < C.card ∧
      (∑ x ∈ C, x) < (∑ x ∈ D, x) ∧
      C.card - D.card ∣ (∑ x ∈ D, x) - (∑ x ∈ C, x) ∧
      ((∑ x ∈ D, x) - (∑ x ∈ C, x)) / (C.card - D.card) = h := by
  have unc (X : Finset ℕ) :
      (∑ x ∈ X, (x + h)) = (∑ x ∈ X, x) + X.card * h := by simp [Finset.sum_add_distrib]
  have hcard : U.card ≠ V.card := by
    intro ec
    have eU := unc U
    have eV := unc V
    rw [ec] at eU
    exact hne (haff U V hU hV ec (by simp only [id_eq]; omega))
  have ordered (X Y : Finset ℕ) (hx : X ⊆ S) (hy : Y ⊆ S) (hlt : Y.card < X.card)
      (he : (∑ x ∈ X, (x + h)) = ∑ x ∈ Y, (x + h)) :
      ∃ C D : Finset ℕ, C ⊆ S ∧ D ⊆ S ∧ Disjoint C D ∧ D.card < C.card ∧
        (∑ x ∈ C, x) < (∑ x ∈ D, x) ∧
        C.card - D.card ∣ (∑ x ∈ D, x) - (∑ x ∈ C, x) ∧
        ((∑ x ∈ D, x) - (∑ x ∈ C, x)) / (C.card - D.card) = h := by
    let C := X \ Y
    let D := Y \ X
    have ca := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter X Y)
    have cb := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Y X)
    rw [Finset.sdiff_union_inter] at ca cb
    rw [Finset.inter_comm Y X] at cb
    have cd : D.card < C.card := by dsimp [C, D]; omega
    have split (L R : Finset ℕ) :
        (∑ x ∈ L \ R, (x + h)) + (∑ x ∈ L ∩ R, (x + h)) = ∑ x ∈ L, (x + h) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L R), Finset.sdiff_union_inter]
    have e1 := split X Y
    have e2 := split Y X
    rw [Finset.inter_comm Y X] at e2
    have eu : (∑ x ∈ C, (x + h)) = ∑ x ∈ D, (x + h) := by dsimp [C, D]; omega
    rw [unc, unc] at eu
    have de : C.card = D.card + (C.card - D.card) := by omega
    have mde : C.card * h = D.card * h + (C.card - D.card) * h := by
      conv_lhs => rw [de, Nat.add_mul]
    have pos := Nat.mul_pos (Nat.sub_pos_of_lt cd) hh
    have es : (∑ x ∈ D, x) - (∑ x ∈ C, x) = (C.card - D.card) * h := by omega
    exact ⟨C, D, Finset.sdiff_subset.trans hx, Finset.sdiff_subset.trans hy,
      Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1),
      cd, by omega, ⟨h, es⟩, by rw [es, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt cd)]⟩
  rcases lt_or_gt_of_ne hcard with hlt | hlt
  · exact ordered V U hV hU hlt hs.symm
  · exact ordered U V hU hV hlt hs

/-- The binary-residue certificate. Its proof is included below. -/
def H1 : Prop :=
  ∀ (k : ℕ) (X : Finset ℕ), X.card = 2 ^ k →
    ∃ S ⊆ X, S.card = k + 1 ∧ (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, id i) = (∑ i ∈ W, id i) → T = W)

/-- On each normalized shape, check only the positive integral quotients supplied
by one affine certificate. The wide-range assumption discards all shifts at least
three times the diameter. Each fixed shape and reference certificate gives a
finite family of elementary subset-sum problems, independent of label size. -/
def H2 : Prop :=
  ∀ (k : ℕ) (X S C D : Finset ℕ), 0 ∈ X → X.card = 2 ^ k →
    S ⊆ X → S.card = k + 1 → (∀ T W : Finset ℕ, T ⊆ S → W ⊆ S → T.card = W.card → (∑ i ∈ T, id i) = (∑ i ∈ W, id i) → T = W) →
    C ⊆ S → D ⊆ S → Disjoint C D → D.card < C.card →
    (∑ x ∈ C, x) < (∑ x ∈ D, x) →
    C.card - D.card ∣ (∑ x ∈ D, x) - (∑ x ∈ C, x) →
    let h := ((∑ x ∈ D, x) - (∑ x ∈ C, x)) / (C.card - D.card)
    (∃ x ∈ X, h < 3 * x) →
    ∃ T ⊆ X, T.card = k + 1 ∧
      ∀ U V : Finset ℕ, U ⊆ T → V ⊆ T →
        (∑ x ∈ U, (x + h)) = (∑ x ∈ V, (x + h)) → U = V

theorem first_hypothesis : H1 := fun k X len => affine_extract k X len.ge

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1.H2 := by
  classical
  intro cert rest k P hzero hsize hwide
  obtain ⟨a, ha, b, hb, hab⟩ := hwide
  by_cases hk : k = 0
  · subst k
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, ?_⟩
    intro U V hU hV he
    have hne : a ≠ 0 := fun h => hzero (h ▸ ha)
    rcases Finset.subset_singleton_iff.mp hU with e | e <;>
      rcases Finset.subset_singleton_iff.mp hV with e' | e' <;> simp_all
  have htwo : 2 ≤ 2 ^ k := by
    cases k with
    | zero => contradiction
    | succ j =>
      have hpos : 0 < 2 ^ j := pow_pos (by decide) _
      rw [pow_succ]
      omega
  have pair : ({a, b} : Finset ℕ) ⊆ P := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have few : ({a, b} : Finset ℕ).card ≤ 2 ^ k := by
    calc
      _ ≤ ({b} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ _ := by simpa using htwo
  obtain ⟨R, hpair, hRP, hlen⟩ := Finset.exists_subsuperset_card_eq pair few hsize
  have har : a ∈ R := hpair (by simp)
  have hbr : b ∈ R := hpair (by simp)
  let h := R.min' ⟨a, har⟩
  have hmem : h ∈ R := Finset.min'_mem _ _
  have hh : 0 < h := Nat.pos_of_ne_zero (fun e => hzero (e ▸ hRP hmem))
  have low (x : ℕ) (hx : x ∈ R) : h ≤ x := Finset.min'_le R x hx
  let X := R.image (fun x => x - h)
  let tr : ℕ ↪ ℕ := ⟨fun x => x + h, fun _ _ e => Nat.add_right_cancel e⟩
  have recover : X.map tr = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      change y - h + h ∈ R
      rwa [Nat.sub_add_cancel (low y hy)]
    · intro hx
      exact Finset.mem_map.mpr ⟨x-h, Finset.mem_image.mpr ⟨x, hx, rfl⟩, Nat.sub_add_cancel (low x hx)⟩
  have hX : X.card = 2 ^ k := by simpa only [← recover, Finset.card_map] using hlen
  have hzX : 0 ∈ X := Finset.mem_image.mpr ⟨h, hmem, Nat.sub_self _⟩
  have broad : ∃ x ∈ X, h < 3 * x := by
    refine ⟨b - h, Finset.mem_image.mpr ⟨b, hbr, rfl⟩, ?_⟩
    have := low a har
    omega
  obtain ⟨S, hS, hscard, hAff⟩ := cert k X hX
  have witness : ∃ T ⊆ X, T.card = k + 1 ∧ ∀ U V : Finset ℕ, U ⊆ T → V ⊆ T →
      (∑ x ∈ U, (x + h)) = (∑ x ∈ V, (x + h)) → U = V := by
    by_cases ok : ∀ U V : Finset ℕ, U ⊆ S → V ⊆ S →
        (∑ x ∈ U, (x + h)) = (∑ x ∈ V, (x + h)) → U = V
    · exact ⟨S, hS, hscard, ok⟩
    · push Not at ok
      obtain ⟨U, V, hU, hV, he, hne⟩ := ok
      obtain ⟨C, D, cS, dS, apart, clt, sumlt, dv, eq⟩ :=
        exceptional_shift S hAff h hh U V hU hV hne he
      have new := rest k X S C D hzX hX hS hscard hAff cS dS apart clt sumlt dv
      dsimp only at new
      rw [eq] at new
      exact new broad
  obtain ⟨T, hT, hTlen, good⟩ := witness
  refine ⟨T.map tr, ?_, by simp [hTlen], ?_⟩
  · exact (recover ▸ (Finset.map_subset_map.mpr hT)).trans hRP
  · intro U V hU hV he
    obtain ⟨A, hA, rfl⟩ := Finset.subset_map_iff.mp hU
    obtain ⟨B, hB, rfl⟩ := Finset.subset_map_iff.mp hV
    rw [Finset.sum_map, Finset.sum_map] at he
    have e := good A B hA hB he
    exact congrArg (Finset.map tr) e

end OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1_H2_R1
