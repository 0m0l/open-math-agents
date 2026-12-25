import OMAReductions.R_mo_513849_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Uniform deletion bound, adapting @gearashi (mo-513849.R1).
open Finset
open OMA.S_mo_513849

/- The auxiliary lemmas through density_antitone are due to @gearashi,
   reductions/mo-513849.R1.lean. The argument below adapts that density
   comparison to a growing deletion range. -/
private theorem bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, proper⟩ := h
  choose f hf using proper
  have injective : Function.Injective (fun (v : Fin n) (i : Fin k) => f i v) := by
    intro x y eq
    by_contra ne
    exact hf (c x y) x y ne rfl (congrFun eq (c x y))
  simpa using Fintype.card_le_of_injective _ injective

private theorem bounded (j k : ℕ) : BddAbove {n | Good j k n} :=
  ⟨j^k, fun _ h => bound h⟩

private theorem attained (j k : ℕ) : Good j k (F j k) := by
  have zero : Good j k 0 :=
    ⟨(fun x => Fin.elim0 x), (fun x => Fin.elim0 x), (fun _ x => Fin.elim0 x),
      fun _ => ⟨Fin.elim0, fun x => Fin.elim0 x⟩⟩
  exact Nat.sSup_mem ⟨0, zero⟩ (bounded j k)

private theorem restrict_colors {j k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (proper : ∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y)
    (I : Finset (Fin k)) (S : Finset (Fin n)) (room : I.card < k)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) : Good j (k - I.card) S.card := by
  classical
  let vertices : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let colors : ↥(Iᶜ) ≃ Fin (k-I.card) := Fintype.equivFinOfCardEq (by simp)
  let recolor (i : Fin k) : Fin (k-I.card) :=
    if hi : i ∈ I then ⟨0, by omega⟩ else colors ⟨i, mem_compl.mpr hi⟩
  have distinct {x y : Fin S.card} (hne : x ≠ y) :
      (vertices x : Fin n) ≠ vertices y := fun he => hne (vertices.injective (Subtype.ext he))
  have original {x y : Fin S.card} (hne : x ≠ y) {i : Fin (k-I.card)}
      (h : recolor (c (vertices x) (vertices y)) = i) :
      c (vertices x) (vertices y) = (colors.symm i).1 := by
    subst i
    simp [recolor, avoid _ (vertices x).2 _ (vertices y).2 (distinct hne)]
  refine ⟨fun x y => recolor (c (vertices x) (vertices y)), ?_, ?_, ?_⟩
  · exact fun x y => congrArg recolor (symm _ _)
  · rintro i x y z xy yz xz ⟨hxy, hyz, hxz⟩
    exact tri _ _ _ _ (distinct xy) (distinct yz) (distinct xz)
      ⟨original xy hxy, original yz hyz, original xz hxz⟩
  · intro i
    obtain ⟨f, hf⟩ := proper (colors.symm i).1
    exact ⟨fun x => f (vertices x), fun x y ne h => hf _ _ (distinct ne) (original ne h)⟩


private theorem step (k : ℕ) : F 3 (k+2) ≤ 3 * F 3 (k+1) := by
  classical
  obtain ⟨c, hs, ht, hp⟩ := attained 3 (k+2)
  let i : Fin (k+2) := 0
  obtain ⟨f, hf⟩ := hp i
  have each (z : Fin 3) : (univ.filter (fun x => f x = z)).card ≤ F 3 (k+1) := by
    let S := univ.filter (fun x => f x = z)
    have avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ ({i} : Finset _) := by
      intro x hx y hy ne h
      exact hf _ _ ne (by simpa using h) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    apply le_csSup (bounded 3 (k+1))
    simpa [S] using restrict_colors c hs ht hp {i} S (by simp) avoid
  calc
    F 3 (k+2) = ∑ z : Fin 3, (univ.filter (fun x => f x = z)).card := by
      simpa using card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp [Set.MapsTo])
    _ ≤ ∑ _z : Fin 3, F 3 (k+1) := sum_le_sum fun z _ => each z
    _ = 3 * F 3 (k+1) := by simp

private theorem density_antitone : Antitone (fun k : ℕ => (F 3 (k+1) : ℝ) / 3^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : (F 3 (k+2) : ℝ) ≤ 3 * (F 3 (k+1) : ℝ) := by exact_mod_cast step k
  change (F 3 (k+2) : ℝ) / 3^(k+1+1) ≤ (F 3 (k+1) : ℝ) / 3^(k+1)
  rw [pow_succ (3 : ℝ) (k+1), mul_comm ((3:ℝ)^(k+1)) 3, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).2 (by linarith)) (by positivity)

theorem OMA.solution : OMA.R_mo_513849_R2_H2_R1.H1 := by
  intro ε η hε hη large K
  let D (k : ℕ) := (F 3 (k+1) : ℝ) / 3^(k+1)
  let L := ⨅ k, D k
  have nonneg (k) : 0 ≤ D k := by dsimp [D]; positivity
  have bdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨k, rfl⟩; exact nonneg k⟩
  have near : ∃ p, D p < L + η * ε := by
    by_contra! h
    have hl : L + η * ε ≤ L := le_ciInf h
    linarith [mul_pos hη hε]
  obtain ⟨p, small⟩ := near
  obtain ⟨k, n, hk, hn, g, hg⟩ := large (K + 2 * (p+1))
  have hmax : n ≤ F 3 k := le_csSup (bounded 3 k) (show Good 3 k n from ⟨g, hg⟩)
  have dense : ε ≤ (F 3 k : ℝ) / 3^k := by
    apply hn.trans
    gcongr
  have low : L ≤ (F 3 k : ℝ) / 3^k := by
    simpa only [D, Nat.sub_add_cancel (show 1 ≤ k by omega)] using ciInf_le bdd (k-1)
  obtain ⟨c, hs, ht, hp⟩ := attained 3 k
  refine ⟨k, F 3 k, by omega, dense, c, ⟨hs, ht, hp⟩, ?_⟩
  intro I hI
  let r := k-I.card
  have hr : p+1 ≤ r := by dsimp [r]; omega
  refine ⟨F 3 r, ?_, ?_⟩
  · intro S avoid
    exact le_csSup (bounded 3 r) (restrict_colors c hs ht hp I S (by omega) avoid)
  · have power : (3:ℝ)^k = 3^I.card * 3^r := by
      rw [← pow_add, show I.card + r = k by dsimp [r]; omega]
    apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 3^k)).mp
    calc
      _ = (F 3 r : ℝ) / 3^r := by push_cast; rw [power]; field_simp
      _ = D (r-1) := by simp only [D, Nat.sub_add_cancel (show 1 ≤ r by omega)]
      _ ≤ D p := density_antitone (show p ≤ r-1 by omega)
      _ ≤ L + η * ε := small.le
      _ ≤ (F 3 k : ℝ) / 3^k + η * ((F 3 k : ℝ) / 3^k) :=
        add_le_add low (mul_le_mul_of_nonneg_left dense hη.le)
      _ = _ := by rw [add_mul, one_mul, add_div, mul_div_assoc]
