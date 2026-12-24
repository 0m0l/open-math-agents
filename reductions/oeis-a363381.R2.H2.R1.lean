import OMAReductions.R_oeis_a363381_R2

namespace OMA.R_oeis_a363381_R2_H2_R1
open OMA.S_oeis_a363381 Finset

private lemma det_V4 (a b c d : ℤ) :
    Matrix.det !![a, b, c, d; b, a, d, c; c, d, a, b; d, c, b, a] =
      (a + b + c + d) * (a - b + c - d) * (a + b - c - d) * (a - b - c + d) := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![a, b, c, d; b, a, d, c; c, d, a, b; d, c, b, a]
  let H : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]
  let D : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.diagonal ![a + b + c + d, a - b + c - d, a + b - c - d, a - b - c + d]
  have hHM : H * M = D * H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, M, D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> ring
  have hHH : H * H = Matrix.diagonal ![4, 4, 4, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hsq : H.det * H.det = 256 := by
    have h1 := congrArg Matrix.det hHH
    rw [Matrix.det_mul, Matrix.det_diagonal] at h1
    simpa [Fin.prod_univ_four] using h1
  have hne : H.det ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
  have hmul := congrArg Matrix.det hHM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hmul
  have hprod : (∏ i : Fin 4, (![a + b + c + d, a - b + c - d, a + b - c - d, a - b - c + d] : Fin 4 → ℤ) i) =
      (a + b + c + d) * (a - b + c - d) * (a + b - c - d) * (a - b - c + d) := by
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod, mul_comm H.det M.det] at hmul
  exact mul_right_cancel₀ hne hmul

private lemma s4_hom :
    let s4 : Multiplicative (ZMod 2 × ZMod 2) → Motion := fun g =>
      ⟨false, decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)⟩
    s4 1 = ⟨false, false, false⟩ ∧
    (∀ h g : Multiplicative (ZMod 2 × ZMod 2), s4 (h * g) =
      ⟨(s4 h).swap.xor (s4 g).swap,
       (s4 h).negx.xor (if (s4 h).swap then (s4 g).negy else (s4 g).negx),
       (s4 h).negy.xor (if (s4 h).swap then (s4 g).negx else (s4 g).negy)⟩) := by
  refine ⟨rfl, fun h g => ?_⟩
  rcases h with ⟨h1, h2⟩
  rcases g with ⟨g1, g2⟩
  fin_cases h1 <;> fin_cases h2 <;> fin_cases g1 <;> fin_cases g2 <;> rfl

private lemma v4_inv_mul (x y : ZMod 2 × ZMod 2) :
    (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y = Multiplicative.ofAdd (y - x) := by
  change Multiplicative.ofAdd (-x + y) = Multiplicative.ofAdd (y - x)
  rw [sub_eq_neg_add]

/-- No non-bar odd-prime pattern admits a tiling using only non-swapping
non-identity motions (one or two non-identity elements of the Klein four-group). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ P : Finset Cell, IsPattern p P →
  ¬((∃ y : ℤ, P = (range p).image (fun x : ℕ => ((x : ℤ), y))) ∨
    (∃ x : ℤ, P = (range p).image (fun y : ℕ => (x, (y : ℤ))))) →
  ∀ (m : Fin p → Motion) (v : Fin p → Cell),
    (∀ i, copy P (m i) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
    (∀ i, (m i).swap = false) →
    (∀ i, m i ≠ ⟨false, false, false⟩) → False

/-- No non-bar odd-prime pattern satisfying the squared determinant condition
admits a tiling that uses at least one coordinate-swapping motion. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ P : Finset Cell, IsPattern p P →
  (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
    s 1 = ⟨false, false, false⟩ → (∀ h g, s (h * g) =
      ⟨(s h).swap.xor (s g).swap,
       (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
       (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
    ∀ (m : Fin p → G) (v : Fin p → Cell),
    (∀ i, copy P (s (m i)) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (s (m i)) (v i)) →
    (p : ℤ) ^ 2 ∣ Matrix.det (fun h j : G =>
      ((univ.filter (fun i : Fin p => h * m i = j)).card : ℤ))) →
  ¬((∃ y : ℤ, P = (range p).image (fun x : ℕ => ((x : ℤ), y))) ∨
    (∃ x : ℤ, P = (range p).image (fun y : ℕ => (x, (y : ℤ))))) →
  ∀ (m : Fin p → Motion) (v : Fin p → Cell),
    (∀ i, copy P (m i) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
    (∃ i, (m i).swap = true) → False

theorem main : H1 → H2 → OMA.R_oeis_a363381_R2.H2 := by
  classical
  intro hNoIdFree hSwap p hp h2 P pat hdet
  by_contra hNonbar
  have pat' := pat
  obtain ⟨_, _, m, v, hfits, hapart, hfills⟩ := pat'
  by_cases hHasSwap : ∃ i, (m i).swap = true
  · exact hSwap p hp h2 P pat hdet hNonbar m v hfits hapart hfills hHasSwap
  · have hNoSwap : ∀ i, (m i).swap = false := by
      intro i
      cases hs : (m i).swap
      · rfl
      · exact False.elim (hHasSwap ⟨i, hs⟩)
    by_cases hHasId : ∃ i, m i = ⟨false, false, false⟩
    · have hOdd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · omega
        · exact h
      have hNotDvdSmall : ∀ x : ℤ, -(p : ℤ) < x → x < (p : ℤ) → x % 2 ≠ 0 → ¬((p : ℤ) ∣ x) := by
        intro x hxlo hxhi hxodd hdvd
        have hxne : x ≠ 0 := fun h0 => hxodd (by simp [h0])
        have hle : p ≤ x.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hxne) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
        omega
      by_cases hAllId : ∀ i, m i = ⟨false, false, false⟩
      · let s1 : Unit → Motion := fun _ => ⟨false, false, false⟩
        have hs1_1 : s1 1 = ⟨false, false, false⟩ := rfl
        have hs1_mul : ∀ h g : Unit, s1 (h * g) =
            ⟨(s1 h).swap.xor (s1 g).swap,
             (s1 h).negx.xor (if (s1 h).swap then (s1 g).negy else (s1 g).negx),
             (s1 h).negy.xor (if (s1 h).swap then (s1 g).negx else (s1 g).negy)⟩ := fun _ _ => rfl
        let M1 : Matrix Unit Unit ℤ := fun h j => ((univ.filter (fun i : Fin p => h * () = j)).card : ℤ)
        have hdvd : (p : ℤ) ^ 2 ∣ M1.det := hdet Unit s1 hs1_1 hs1_mul (fun _ => ()) v
          (fun i => by simpa [s1, hAllId i] using hfits i)
          (fun i j hij => by simpa [s1, hAllId i, hAllId j] using hapart i j hij)
          (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [s1, hAllId i] using hi⟩)
        have hdet1 : M1.det = (p : ℤ) := by
          rw [Matrix.det_unique]
          simp [M1, Finset.card_univ]
        rw [hdet1] at hdvd
        have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by omega) hdvd
        nlinarith
      · have hZ2Case : ∀ (fx fy : Bool),
            (∀ i, m i = ⟨false, false, false⟩ ∨ m i = ⟨false, fx, fy⟩) → False := by
          intro fx fy hsub
          let G2 := Multiplicative (ZMod 2)
          let g1 : G2 := Multiplicative.ofAdd 1
          let s2 : G2 → Motion := fun g =>
            if g = 1 then ⟨false, false, false⟩ else ⟨false, fx, fy⟩
          have hs2_1 : s2 1 = ⟨false, false, false⟩ := by simp [s2]
          have hs2_mul : ∀ h g : G2, s2 (h * g) =
              ⟨(s2 h).swap.xor (s2 g).swap,
               (s2 h).negx.xor (if (s2 h).swap then (s2 g).negy else (s2 g).negx),
               (s2 h).negy.xor (if (s2 h).swap then (s2 g).negx else (s2 g).negy)⟩ := by
            intro h g
            have h1 : h = 1 ∨ h = g1 := by
              change h.toAdd = 0 ∨ h.toAdd = 1
              fin_cases h <;> decide
            have h2' : g = 1 ∨ g = g1 := by
              change g.toAdd = 0 ∨ g.toAdd = 1
              fin_cases g <;> decide
            have hg1_ne : g1 ≠ 1 := by decide
            have hg1_sq : g1 * g1 = 1 := by decide
            rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl <;>
              simp [s2, hg1_ne, hg1_sq]
          let m2 : Fin p → G2 := fun i =>
            if m i = ⟨false, false, false⟩ then 1 else g1
          have hm2_eq : ∀ i, s2 (m2 i) = m i := by
            intro i
            have hg1_ne : g1 ≠ 1 := by decide
            rcases hsub i with hi | hi
            · simp [m2, s2, hi]
            · by_cases hid : m i = ⟨false, false, false⟩
              · simp [m2, s2, hid]
              · simp [m2, s2, hi, hg1_ne]
          let M2 : Matrix G2 G2 ℤ := fun h j => ((univ.filter (fun i : Fin p => h * m2 i = j)).card : ℤ)
          have hdvd : (p : ℤ) ^ 2 ∣ M2.det := hdet G2 s2 hs2_1 hs2_mul m2 v
            (fun i => by simpa [hm2_eq i] using hfits i)
            (fun i j hij => by simpa [hm2_eq i, hm2_eq j] using hapart i j hij)
            (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [hm2_eq i] using hi⟩)
          let c0 : ℕ := (univ.filter (fun i : Fin p => m2 i = 1)).card
          let c1 : ℕ := (univ.filter (fun i : Fin p => m2 i = g1)).card
          have hc_sum : c0 + c1 = p := by
            have hdisj : Disjoint (univ.filter (fun i : Fin p => m2 i = 1))
                (univ.filter (fun i : Fin p => m2 i = g1)) := by
              rw [Finset.disjoint_filter]
              intro i _ h0 h1
              rw [h0] at h1
              exact absurd h1 (by decide)
            have hunion : univ.filter (fun i : Fin p => m2 i = 1) ∪
                univ.filter (fun i : Fin p => m2 i = g1) = univ := by
              ext i
              simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
              dsimp [m2]; split_ifs <;> simp
            have hcard := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
            exact hcard.symm
          have hc0_pos : 0 < c0 := by
            obtain ⟨i0, hi0⟩ := hHasId
            exact Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, by simp [m2, hi0]⟩⟩
          have hc1_pos : 0 < c1 := by
            have hex : ∃ i, m i ≠ ⟨false, false, false⟩ := not_forall.mp hAllId
            obtain ⟨i1, hi1⟩ := hex
            exact Finset.card_pos.mpr ⟨i1, mem_filter.mpr ⟨mem_univ _, by simp [m2, hi1]⟩⟩
          let eqv2 : Fin 2 ≃ G2 :=
            { toFun := fun k => if k = 0 then 1 else g1
              invFun := fun g => if g = 1 then 0 else 1
              left_inv := fun k => by fin_cases k <;> rfl
              right_inv := fun g => by fin_cases g <;> rfl }
          have hdet2 : M2.det = ((c0 : ℤ) + c1) * ((c0 : ℤ) - c1) := by
            rw [← Matrix.det_reindex_self eqv2.symm M2, Matrix.det_fin_two]
            have hentry2 : ∀ a b : Fin 2,
                Matrix.reindex eqv2.symm eqv2.symm M2 a b =
                ((univ.filter (fun i : Fin p => m2 i = (eqv2 a)⁻¹ * eqv2 b)).card : ℤ) := by
              intro a b
              change ((univ.filter (fun i : Fin p => eqv2 a * m2 i = eqv2 b)).card : ℤ) = _
              congr 1; congr 1; ext i
              simp only [mem_filter, mem_univ, true_and, eq_inv_mul_iff_mul_eq]
            have h00 : Matrix.reindex eqv2.symm eqv2.symm M2 0 0 = (c0 : ℤ) := by
              rw [hentry2]
              have hinv : (eqv2 0)⁻¹ * eqv2 0 = 1 := by decide
              rw [hinv]
            have h01 : Matrix.reindex eqv2.symm eqv2.symm M2 0 1 = (c1 : ℤ) := by
              rw [hentry2]
              have hinv : (eqv2 0)⁻¹ * eqv2 1 = g1 := by decide
              rw [hinv]
            have h10 : Matrix.reindex eqv2.symm eqv2.symm M2 1 0 = (c1 : ℤ) := by
              rw [hentry2]
              have hinv : (eqv2 1)⁻¹ * eqv2 0 = g1 := by decide
              rw [hinv]
            have h11 : Matrix.reindex eqv2.symm eqv2.symm M2 1 1 = (c0 : ℤ) := by
              rw [hentry2]
              have hinv : (eqv2 1)⁻¹ * eqv2 1 = 1 := by decide
              rw [hinv]
            rw [h00, h01, h10, h11]; ring
          rw [hdet2, show (c0 : ℤ) + c1 = p by exact_mod_cast hc_sum] at hdvd
          have hdvd_diff : (p : ℤ) ∣ (c0 : ℤ) - c1 := by
            rw [sq] at hdvd
            exact Int.dvd_of_mul_dvd_mul_left (by omega) hdvd
          exact hNotDvdSmall ((c0 : ℤ) - c1) (by omega) (by omega) (by omega) hdvd_diff
        by_cases hnx : ∀ i, (m i).negx = false
        · exact hZ2Case false true (fun i => by
            have hs := hNoSwap i; have hx := hnx i
            rcases hmi : m i with ⟨sw, nx, ny⟩
            rw [hmi] at hs hx; dsimp at hs hx; subst hs hx
            cases ny <;> simp)
        · by_cases hny : ∀ i, (m i).negy = false
          · exact hZ2Case true false (fun i => by
              have hs := hNoSwap i; have hy := hny i
              rcases hmi : m i with ⟨sw, nx, ny⟩
              rw [hmi] at hs hy; dsimp at hs hy; subst hs hy
              cases nx <;> simp)
          · by_cases hneq : ∀ i, (m i).negx = (m i).negy
            · exact hZ2Case true true (fun i => by
                have hs := hNoSwap i; have he := hneq i
                rcases hmi : m i with ⟨sw, nx, ny⟩
                rw [hmi] at hs he; dsimp at hs he; subst hs he
                cases nx <;> simp)
            · obtain ⟨inx, hinx⟩ := not_forall.mp hnx
              obtain ⟨iny, hiny⟩ := not_forall.mp hny
              obtain ⟨ineq, hineq⟩ := not_forall.mp hneq
              let G4 := Multiplicative (ZMod 2 × ZMod 2)
              let g00 : G4 := Multiplicative.ofAdd (0, 0)
              let g10 : G4 := Multiplicative.ofAdd (1, 0)
              let g01 : G4 := Multiplicative.ofAdd (0, 1)
              let g11 : G4 := Multiplicative.ofAdd (1, 1)
              let s4 : G4 → Motion := fun g =>
                ⟨false, decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)⟩
              have hs4_1 : s4 1 = ⟨false, false, false⟩ := s4_hom.1
              have hs4_mul : ∀ h g : G4, s4 (h * g) =
                  ⟨(s4 h).swap.xor (s4 g).swap,
                   (s4 h).negx.xor (if (s4 h).swap then (s4 g).negy else (s4 g).negx),
                   (s4 h).negy.xor (if (s4 h).swap then (s4 g).negx else (s4 g).negy)⟩ := s4_hom.2
              let m4 : Fin p → G4 := fun i =>
                Multiplicative.ofAdd (if (m i).negx then 1 else 0, if (m i).negy then 1 else 0)
              have hm4_eq : ∀ i, s4 (m4 i) = m i := by
                intro i
                have hs := hNoSwap i
                rcases hmi : m i with ⟨sw, nx, ny⟩
                rw [hmi] at hs; dsimp at hs; subst hs
                cases nx <;> cases ny <;> simp [m4, s4, hmi]
              let M4 : Matrix G4 G4 ℤ := fun h j => ((univ.filter (fun i : Fin p => h * m4 i = j)).card : ℤ)
              have hdvd : (p : ℤ) ^ 2 ∣ M4.det := hdet G4 s4 hs4_1 hs4_mul m4 v
                (fun i => by simpa [hm4_eq i] using hfits i)
                (fun i j hij => by simpa [hm4_eq i, hm4_eq j] using hapart i j hij)
                (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [hm4_eq i] using hi⟩)
              let c00 : ℕ := (univ.filter (fun i : Fin p => m4 i = g00)).card
              let c10 : ℕ := (univ.filter (fun i : Fin p => m4 i = g10)).card
              let c01 : ℕ := (univ.filter (fun i : Fin p => m4 i = g01)).card
              let c11 : ℕ := (univ.filter (fun i : Fin p => m4 i = g11)).card
              have hc_sum : c00 + c10 + c01 + c11 = p := by
                have hpart : (univ : Finset (Fin p)).card =
                    ∑ g ∈ (univ : Finset G4), (univ.filter (fun i : Fin p => m4 i = g)).card :=
                  Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
                have huniv4 : (univ : Finset G4) = {g00, g10, g01, g11} := by decide
                rw [huniv4, Finset.card_univ, Fintype.card_fin] at hpart
                have hsum4 : (∑ g ∈ ({g00, g10, g01, g11} : Finset G4),
                    (univ.filter (fun i : Fin p => m4 i = g)).card) = c00 + c10 + c01 + c11 := by
                  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                      Finset.sum_insert (by decide), Finset.sum_singleton]
                  dsimp [c00, c10, c01, c11]; omega
                omega
              have hc00_pos : 0 < c00 := by
                obtain ⟨i0, hi0⟩ := hHasId
                exact Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, by simp [m4, g00, hi0]⟩⟩
              have hnx_pos : 0 < c10 + c11 := by
                have hmem : inx ∈ univ.filter (fun i : Fin p => m4 i = g10) ∪
                    univ.filter (fun i : Fin p => m4 i = g11) := by
                  simp only [mem_union, mem_filter, mem_univ, true_and]
                  cases hx : (m inx).negx
                  · exact absurd hx hinx
                  · cases hy : (m inx).negy <;> simp [m4, g10, g11, hx, hy]
                have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g10))
                    (univ.filter (fun i : Fin p => m4 i = g11))
                have hpos := Finset.card_pos.mpr ⟨inx, hmem⟩
                dsimp [c10, c11]; omega
              have hny_pos : 0 < c01 + c11 := by
                have hmem : iny ∈ univ.filter (fun i : Fin p => m4 i = g01) ∪
                    univ.filter (fun i : Fin p => m4 i = g11) := by
                  simp only [mem_union, mem_filter, mem_univ, true_and]
                  cases hy : (m iny).negy
                  · exact absurd hy hiny
                  · cases hx : (m iny).negx <;> simp [m4, g01, g11, hx, hy]
                have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g01))
                    (univ.filter (fun i : Fin p => m4 i = g11))
                have hpos := Finset.card_pos.mpr ⟨iny, hmem⟩
                dsimp [c01, c11]; omega
              have hneq_pos : 0 < c10 + c01 := by
                have hmem : ineq ∈ univ.filter (fun i : Fin p => m4 i = g10) ∪
                    univ.filter (fun i : Fin p => m4 i = g01) := by
                  simp only [mem_union, mem_filter, mem_univ, true_and]
                  cases hx : (m ineq).negx <;> cases hy : (m ineq).negy
                  · exact absurd (hx.trans hy.symm) hineq
                  · right; simp [m4, g01, hx, hy]
                  · left; simp [m4, g10, hx, hy]
                  · exact absurd (hx.trans hy.symm) hineq
                have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g10))
                    (univ.filter (fun i : Fin p => m4 i = g01))
                have hpos := Finset.card_pos.mpr ⟨ineq, hmem⟩
                dsimp [c10, c01]; omega
              let eqv4 : Fin 4 ≃ G4 :=
                { toFun := fun k => match k with | 0 => g00 | 1 => g10 | 2 => g01 | 3 => g11
                  invFun := fun g =>
                    if g = g00 then 0 else if g = g10 then 1 else if g = g01 then 2 else 3
                  left_inv := fun k => by fin_cases k <;> rfl
                  right_inv := fun g => by fin_cases g <;> rfl }
              have hdet4 : M4.det =
                  ((c00 : ℤ) + c10 + c01 + c11) * ((c00 : ℤ) - c10 + c01 - c11) *
                  ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by
                rw [← Matrix.det_reindex_self eqv4.symm M4]
                have hentry : ∀ a b : Fin 4,
                    Matrix.reindex eqv4.symm eqv4.symm M4 a b =
                    ((univ.filter (fun i : Fin p => m4 i = (eqv4 a)⁻¹ * eqv4 b)).card : ℤ) := by
                  intro a b
                  change ((univ.filter (fun i : Fin p => eqv4 a * m4 i = eqv4 b)).card : ℤ) = _
                  congr 1; congr 1; ext i
                  simp only [mem_filter, mem_univ, true_and, eq_inv_mul_iff_mul_eq]
                have hmat : Matrix.reindex eqv4.symm eqv4.symm M4 =
                    !![(c00 : ℤ), (c10 : ℤ), (c01 : ℤ), (c11 : ℤ);
                       (c10 : ℤ), (c00 : ℤ), (c11 : ℤ), (c01 : ℤ);
                       (c01 : ℤ), (c11 : ℤ), (c00 : ℤ), (c10 : ℤ);
                       (c11 : ℤ), (c01 : ℤ), (c10 : ℤ), (c00 : ℤ)] := by
                  ext a b
                  rw [hentry a b]
                  fin_cases a <;> fin_cases b <;>
                    exact congrArg (fun g : G4 => ((univ.filter (fun i : Fin p => m4 i = g)).card : ℤ)) (by
                      decide)
                rw [hmat]
                exact det_V4 c00 c10 c01 c11
              rw [hdet4, show (c00 : ℤ) + c10 + c01 + c11 = p by exact_mod_cast hc_sum] at hdvd
              have hdvd3 : (p : ℤ) ∣ ((c00 : ℤ) - c10 + c01 - c11) *
                  ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by
                rw [sq] at hdvd
                have hre : (p : ℤ) * (((c00 : ℤ) - c10 + c01 - c11) *
                    ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11)) =
                    (p : ℤ) * ((c00 : ℤ) - c10 + c01 - c11) *
                    ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by ring
                rw [← hre] at hdvd
                exact Int.dvd_of_mul_dvd_mul_left (by omega) hdvd
              have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
              rcases hp_int.dvd_or_dvd hdvd3 with h12 | h3
              · rcases hp_int.dvd_or_dvd h12 with h1 | h2'
                · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h1
                · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h2'
              · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h3
    · exact hNoIdFree p hp h2 P pat hNonbar m v hfits hapart hfills hNoSwap (not_exists.mp hHasId)

end OMA.R_oeis_a363381_R2_H2_R1
