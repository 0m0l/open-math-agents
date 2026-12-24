import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1

-- Step Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R3.H1.R1.H2: hypothesis H2 of reduction Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R3.H1.R1
-- Credit: @orangekj
-- H2 := ∀ (P : ℕ) [NeZero P], P.Prime → ∀ (u v : ZMod P) (L : ℕ), let S := (range L).image (fun i => (u + (i : ZMod P)*v).val) ∃ (k : ℕ) (a d l : Fin k → ℕ), let A := fun j => (range (l j)).image (fun r => a j + r*d j) (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧ univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card
-- Proof: Dirichlet gives q ≤ √L with q·v mod P small (or its negative small, handled by reversing
-- the progression); splitting indices by residue mod q and by wrap count gives at most 3√L+2 pieces.

open Finset Real
open scoped BigOperators Classical

namespace E138S

lemma cdiv_le_iff' {t : ℕ} (ht : 0 < t) (A j : ℕ) : (A + t - 1) / t ≤ j ↔ A ≤ j * t := by
  rw [Nat.div_le_iff_le_mul_add_pred ht, mul_comm t j]
  omega

lemma lt_cdiv_iff' {t : ℕ} (ht : 0 < t) (B j : ℕ) : j < (B + t - 1) / t ↔ j * t < B := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le ht, add_mul, one_mul]
  omega

lemma div_eq_iff' {P : ℕ} (hP : 0 < P) (n w : ℕ) : n / P = w ↔ w * P ≤ n ∧ n < w * P + P := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self n P, Nat.lt_div_mul_add hP⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; exact h2)

/-- Splitting the index set by residue class mod `q` and by wrap count turns the
cyclic sequence `g` into ordinary progressions of difference `t`. -/
lemma core (P q t m L : ℕ) (g : ℕ → ℕ) (hP : 0 < P) (hq : 0 < q) (ht : 0 < t)
    (hg : ∀ i, g i < P) (hrec : ∀ r j, g (r + q * j) = (g r + j * t) % P)
    (hinj : Set.InjOn g (range L)) (htm : t * m < P) :
    ∃ (T : Finset (ℕ × ℕ)) (piece : ℕ × ℕ → Finset ℕ) (a l : ℕ × ℕ → ℕ),
      (∀ p ∈ T, piece p = (range (l p)).image (fun s => a p + s * t)) ∧
      (T : Set (ℕ × ℕ)).PairwiseDisjoint piece ∧
      T.biUnion piece = (range L).image g ∧
      m * T.card ≤ 2 * m * q + L := by
  let lam : ℕ → ℕ × ℕ := fun i => (i % q, (g (i % q) + (i / q) * t) / P)
  let J : ℕ → ℕ := fun r => (L - 1 - r) / q
  let j0 : ℕ × ℕ → ℕ := fun p => (p.2 * P - g p.1 + t - 1) / t
  let j1 : ℕ × ℕ → ℕ := fun p => min (J p.1 + 1) (((p.2 + 1) * P - g p.1 + t - 1) / t)
  have hdecomp : ∀ i, g i = (g (i % q) + (i / q) * t) % P := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i q]
    exact hrec _ _
  have key : ∀ r w j, r < L →
      ((r + q * j < L ∧ (g r + j * t) / P = w) ↔ (j0 (r, w) ≤ j ∧ j < j1 (r, w))) := by
    intro r w j hrL
    simp only [j0, j1, J, lt_min_iff]
    rw [cdiv_le_iff' ht, lt_cdiv_iff' ht, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq,
      div_eq_iff' hP, add_mul, one_mul, mul_comm j q]
    omega
  refine ⟨(range L).image lam, fun p => ((range L).filter (fun i => lam i = p)).image g,
    fun p => g p.1 + j0 p * t - p.2 * P, fun p => j1 p - j0 p, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, w⟩ hp
    obtain ⟨i0, hi0, hl0⟩ := mem_image.mp hp
    have hr0 : i0 % q = r := congrArg Prod.fst hl0
    have hrq : r < q := hr0 ▸ Nat.mod_lt _ hq
    have hrL : r < L := hr0 ▸ lt_of_le_of_lt (Nat.mod_le _ _) (mem_range.mp hi0)
    have hA : w * P - g r ≤ j0 (r, w) * t := (cdiv_le_iff' ht _ _).mp le_rfl
    ext x
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hiL, hli⟩, rfl⟩
      have hr : i % q = r := congrArg Prod.fst hli
      have hw : (g r + (i / q) * t) / P = w := by
        have h := congrArg Prod.snd hli
        simp only [lam, hr] at h
        exact h
      have hi : r + q * (i / q) = i := by rw [← hr]; exact Nat.mod_add_div i q
      have hk := (key r w (i / q) hrL).mp ⟨by rw [hi]; exact hiL, hw⟩
      refine ⟨i / q - j0 (r, w), by omega, ?_⟩
      have hm := Nat.div_add_mod (g r + (i / q) * t) P
      rw [hw, mul_comm P w] at hm
      have hmul : (i / q - j0 (r, w)) * t = (i / q) * t - j0 (r, w) * t := Nat.sub_mul _ _ _
      have hle : j0 (r, w) * t ≤ (i / q) * t := Nat.mul_le_mul_right _ hk.1
      rw [hdecomp i, hr, hmul]
      omega
    · rintro ⟨s, hs, rfl⟩
      have hk : j0 (r, w) ≤ j0 (r, w) + s ∧ j0 (r, w) + s < j1 (r, w) := ⟨by omega, by omega⟩
      obtain ⟨hiL, hw⟩ := (key r w _ hrL).mpr hk
      refine ⟨r + q * (j0 (r, w) + s), ⟨hiL, ?_⟩, ?_⟩
      · have h1 : (r + q * (j0 (r, w) + s)) % q = r := by
          rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hrq
        have h2 : (r + q * (j0 (r, w) + s)) / q = j0 (r, w) + s := by
          rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrq, zero_add]
        simp only [lam, h1, h2, hw]
      · rw [hrec]
        have hm := Nat.div_add_mod (g r + (j0 (r, w) + s) * t) P
        rw [hw, mul_comm P w] at hm
        have e1 : (j0 (r, w) + s) * t = j0 (r, w) * t + s * t := add_mul _ _ _
        rw [e1] at hm ⊢
        omega
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_filter, mem_range] at hx hx'
    obtain ⟨i, ⟨hi, hl⟩, rfl⟩ := hx
    obtain ⟨i', ⟨hi', hl'⟩, he⟩ := hx'
    have : i' = i := hinj (by simpa using hi') (by simpa using hi) he
    subst this
    exact hne (hl.symm.trans hl')
  · ext x
    simp only [mem_biUnion, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨p, _, i, ⟨hi, _⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨lam i, ⟨i, hi, rfl⟩, i, ⟨hi, rfl⟩, rfl⟩
  · let W : ℕ → ℕ := fun r => (g r + J r * t) / P
    have hsub : (range L).image lam ⊆
        (range q).biUnion (fun r => (range (W r + 1)).image (fun w => (r, w))) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      have hiL := mem_range.mp hi
      refine mem_biUnion.mpr ⟨i % q, mem_range.mpr (Nat.mod_lt _ hq),
        mem_image.mpr ⟨(g (i % q) + (i / q) * t) / P, mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩⟩
      apply Nat.div_le_div_right
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      rw [Nat.le_div_iff_mul_le hq]
      have := Nat.mod_add_div i q
      rw [mul_comm] at this
      omega
    have hcard1 : ((range L).image lam).card ≤ ∑ r ∈ range q, (W r + 1) :=
      (card_le_card hsub).trans (card_biUnion_le.trans
        (sum_le_sum fun r _ => card_image_le.trans (card_range _).le))
    have hWr : ∀ r ∈ range q, W r * P ≤ P + L / q * t := by
      intro r _
      have h1 : W r * P ≤ g r + J r * t := Nat.div_mul_le_self _ _
      have h2 : J r ≤ L / q := Nat.div_le_div_right (by omega)
      have h3 : J r * t ≤ L / q * t := Nat.mul_le_mul_right _ h2
      have h4 := hg r
      omega
    have hX : (∑ r ∈ range q, W r) * P ≤ q * P + L * t := by
      rw [sum_mul]
      calc ∑ r ∈ range q, W r * P ≤ ∑ r ∈ range q, (P + L / q * t) := sum_le_sum hWr
        _ = q * (P + L / q * t) := by rw [sum_const, card_range, smul_eq_mul]
        _ = q * P + q * (L / q) * t := by ring
        _ ≤ q * P + L * t := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_div_le L q)) _
    have hmX : m * (∑ r ∈ range q, W r) ≤ m * q + L := by
      have h : P * (m * ∑ r ∈ range q, W r) ≤ P * (m * q + L) := by
        calc P * (m * ∑ r ∈ range q, W r) = m * ((∑ r ∈ range q, W r) * P) := by ring
          _ ≤ m * (q * P + L * t) := Nat.mul_le_mul_left _ hX
          _ = P * (m * q) + L * (t * m) := by ring
          _ ≤ P * (m * q) + L * P := Nat.add_le_add_left (Nat.mul_le_mul_left _ htm.le) _
          _ = P * (m * q + L) := by ring
      exact Nat.le_of_mul_le_mul_left h hP
    have hsum : ∑ r ∈ range q, (W r + 1) = (∑ r ∈ range q, W r) + q := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    calc m * ((range L).image lam).card ≤ m * ((∑ r ∈ range q, W r) + q) :=
          Nat.mul_le_mul_left _ (hsum ▸ hcard1)
      _ = m * (∑ r ∈ range q, W r) + m * q := by ring
      _ ≤ 2 * m * q + L := by
        have e : 2 * m * q = 2 * (m * q) := by ring
        omega

lemma pack (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (piece : ℕ × ℕ → Finset ℕ) (a d l : ℕ × ℕ → ℕ)
    (hpiece : ∀ p ∈ T, piece p = (range (l p)).image (fun s => a p + s * d p))
    (hd : ∀ p ∈ T, 0 < d p)
    (hdis : (T : Set (ℕ × ℕ)).PairwiseDisjoint piece)
    (hcov : T.biUnion piece = S)
    (hcard : T.card ^ 2 ≤ 16 * S.card) :
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card := by
  let e := T.equivFin.symm
  have hA : ∀ j, (range (l (e j))).image (fun r => a (e j) + r * d (e j)) = piece (e j) :=
    fun j => (hpiece _ (e j).2).symm
  refine ⟨T.card, fun j => a (e j), fun j => d (e j), fun j => l (e j), ?_, ?_, ?_, ?_⟩
  · exact fun j => hd _ (e j).2
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [hA, hA]
    exact hdis (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · ext x
    simp only [mem_biUnion, mem_univ, true_and]
    rw [← hcov, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      rw [hA] at hj
      exact ⟨_, (e j).2, hj⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨e.symm ⟨p, hp⟩, ?_⟩
      rw [hA, Equiv.apply_symm_apply]
      exact hx
  · exact_mod_cast hcard

lemma singletons (S : Finset ℕ) (h : S.card ≤ 16) :
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card := by
  have hinj : Function.Injective (fun x : ℕ => (x, 0)) := fun x y hxy => by
    simpa using hxy
  refine pack S (S.image (fun x => (x, 0))) (fun p => {p.1}) (fun p => p.1) (fun _ => 1)
    (fun _ => 1) ?_ ?_ ?_ ?_ ?_
  · intro p _
    ext x
    simp
  · intro _ _
    exact Nat.one_pos
  · intro p hp p' hp' hne
    rw [coe_image] at hp hp'
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨y, _, rfl⟩ := hp'
    simp only [Function.onFun, disjoint_singleton]
    intro hxy
    exact hne (by rw [hxy])
  · ext x
    simp
  · rw [card_image_of_injective _ hinj]
    nlinarith

lemma dir_aux (P W m i j : ℕ) (hP : 0 < P) (hij : i < j) (hjm : j ≤ m)
    (hf : (i * W % P) * m / P = (j * W % P) * m / P) :
    ∃ q, 0 < q ∧ q ≤ m ∧ (q * W % P * m < P ∨ (P - q * W % P) * m < P) := by
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hz : (j - i) * W % P < P := Nat.mod_lt _ hP
  have hyi : i * W % P < P := Nat.mod_lt _ hP
  have hyj : j * W % P = (i * W % P + (j - i) * W % P) % P := by
    rw [← Nat.add_mod, ← add_mul, Nat.add_sub_cancel' hij.le]
  have h1 : (i * W % P) * m / P * P ≤ (i * W % P) * m := Nat.div_mul_le_self _ _
  have h2 : (i * W % P) * m < (i * W % P) * m / P * P + P := Nat.lt_div_mul_add hP
  have h3 : (j * W % P) * m / P * P ≤ (j * W % P) * m := Nat.div_mul_le_self _ _
  have h4 : (j * W % P) * m < (j * W % P) * m / P * P + P := Nat.lt_div_mul_add hP
  rw [← hf] at h3 h4
  by_cases hc : i * W % P + (j - i) * W % P < P
  · left
    have hy : j * W % P = i * W % P + (j - i) * W % P := by rw [hyj, Nat.mod_eq_of_lt hc]
    have e : (j * W % P) * m = (i * W % P) * m + ((j - i) * W % P) * m := by rw [hy, add_mul]
    omega
  · right
    have hy : j * W % P + P = i * W % P + (j - i) * W % P := by
      rw [hyj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have e : (i * W % P) * m = (j * W % P) * m + (P - (j - i) * W % P) * m := by
      rw [← add_mul]
      congr 1
      omega
    omega

lemma dirichlet (P W m : ℕ) (hP : 0 < P) (hm : 0 < m) :
    ∃ q, 0 < q ∧ q ≤ m ∧ (q * W % P * m < P ∨ (P - q * W % P) * m < P) := by
  have hmaps : Set.MapsTo (fun i => (i * W % P) * m / P) (range (m + 1) : Set ℕ)
      (range m : Set ℕ) := by
    intro i _
    simp only [coe_range, Set.mem_Iio]
    rw [Nat.div_lt_iff_lt_mul hP]
    have := Nat.mod_lt (i * W) hP
    nlinarith
  obtain ⟨i, hi, j, hj, hne, hij⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  simp only [mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact dir_aux P W m i j hP h (by omega) hij
  · exact dir_aux P W m j i hP h (by omega) hij.symm

lemma injOn_aux (P : ℕ) (hp : P.Prime) (u v : ZMod P) (L : ℕ) (hLP : L ≤ P) (hv : v ≠ 0) :
    Set.InjOn (fun i : ℕ => (u + (i : ZMod P) * v).val) (range L) := by
  haveI := Fact.mk hp
  intro i hi i' hi' h
  simp only [coe_range, Set.mem_Iio] at hi hi'
  have h1 : u + (i : ZMod P) * v = u + (i' : ZMod P) * v := ZMod.val_injective P h
  have h2 : (i : ZMod P) = (i' : ZMod P) := mul_right_cancel₀ hv (add_left_cancel h1)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact h2

lemma minus_to_plus (P : ℕ) (u v : ZMod P) (L : ℕ) (hL : 0 < L) :
    (range L).image (fun i : ℕ => (u + (i : ZMod P) * v).val) =
    (range L).image (fun i : ℕ => ((u + ((L - 1 : ℕ) : ZMod P) * v) + (i : ZMod P) * (-v)).val) := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨L - 1 - i, by omega, ?_⟩
    congr 1
    rw [Nat.cast_sub (by omega : i ≤ L - 1)]
    ring
  · rintro ⟨i, hi, rfl⟩
    refine ⟨L - 1 - i, by omega, ?_⟩
    congr 1
    rw [Nat.cast_sub (by omega : i ≤ L - 1)]
    ring

lemma plus_case (P : ℕ) [NeZero P] (hp : P.Prime) (u v : ZMod P) (L q m : ℕ) (S : Finset ℕ)
    (hS : S = (range L).image (fun i : ℕ => (u + (i : ZMod P) * v).val))
    (hLP : L ≤ P) (hv : v ≠ 0) (hq0 : 0 < q) (hqm : q ≤ m) (hm2 : 2 ≤ m)
    (hmL : m * m ≤ L) (hLm : L < (m + 1) * (m + 1))
    (ht0 : 0 < ((q : ZMod P) * v).val) (htm : ((q : ZMod P) * v).val * m < P) :
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card := by
  have hrec : ∀ r j, (u + ((r + q * j : ℕ) : ZMod P) * v).val =
      ((u + (r : ZMod P) * v).val + j * ((q : ZMod P) * v).val) % P := by
    intro r j
    rw [← ZMod.val_natCast]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hinj := injOn_aux P hp u v L hLP hv
  obtain ⟨T, piece, a, l, hpiece, hdis, hcov, hcard⟩ :=
    core P q (((q : ZMod P) * v).val) m L (fun i : ℕ => (u + (i : ZMod P) * v).val)
      (NeZero.pos P) hq0 ht0 (fun i => ZMod.val_lt _) hrec hinj htm
  have hScard : S.card = L := by rw [hS, card_image_of_injOn hinj, card_range]
  refine pack S T piece a (fun _ => ((q : ZMod P) * v).val) l hpiece (fun _ _ => ht0) hdis
    (hcov.trans hS.symm) ?_
  rw [hScard]
  have hk : T.card ≤ 3 * m + 2 := by
    have h : m * T.card ≤ m * (3 * m + 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h (by omega)
  nlinarith

end E138S

open E138S

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1.H2 := by
  intro P _ hp u v L S
  have hS : S = (range L).image (fun i : ℕ => (u + (i : ZMod P) * v).val) := by
    ext x
    simp [S]
  by_cases hsmall' : S.card ≤ 16
  · exact singletons S hsmall'
  have hsmall := not_le.mp hsmall'
  have := Fact.mk hp
  have hP0 : 0 < P := hp.pos
  have hv : v ≠ 0 := by
    rintro rfl
    have : S.card ≤ 1 := by
      rw [hS]
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_image, mul_zero, add_zero] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      rfl
    omega
  have hS' : S = (range (min L P)).image (fun i : ℕ => (u + (i : ZMod P) * v).val) := by
    rw [hS]
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i % P, lt_min (lt_of_le_of_lt (Nat.mod_le _ _) hi) (Nat.mod_lt _ hP0), ?_⟩
      rw [ZMod.natCast_mod]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, lt_of_lt_of_le hi (min_le_left _ _), rfl⟩
  have hL'P : min L P ≤ P := min_le_right _ _
  have hinj := injOn_aux P hp u v (min L P) hL'P hv
  have hcardS : S.card = min L P := by rw [hS', card_image_of_injOn hinj, card_range]
  have h16 : 16 ≤ min L P := by omega
  have hm4 : 4 ≤ Nat.sqrt (min L P) := Nat.le_sqrt.mpr (by omega)
  have hmL : Nat.sqrt (min L P) * Nat.sqrt (min L P) ≤ min L P := Nat.sqrt_le _
  have hLm : min L P < (Nat.sqrt (min L P) + 1) * (Nat.sqrt (min L P) + 1) := Nat.lt_succ_sqrt _
  obtain ⟨q, hq0, hqm, hcase⟩ := dirichlet P v.val (Nat.sqrt (min L P)) hP0 (by omega)
  have hmm : Nat.sqrt (min L P) < Nat.sqrt (min L P) * Nat.sqrt (min L P) := by nlinarith
  have hqP : q < P := by omega
  have hqv : ((q : ZMod P) * v).val = q * v.val % P := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hqP]
  rcases hcase with hplus | hminus
  · have ht0 : 0 < q * v.val % P := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h
      · exact absurd (Nat.le_of_dvd hq0 h) (by omega)
      · have hv0 : v.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
        exact hv0 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt v))
    exact plus_case P hp u v (min L P) q (Nat.sqrt (min L P)) S hS' hL'P hv hq0 hqm (by omega)
      hmL hLm (by rw [hqv]; exact ht0) (by rw [hqv]; exact hplus)
  · have hz : q * v.val % P < P := Nat.mod_lt _ hP0
    have hqv0 : (q : ZMod P) * v ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hqv
      rw [← hqv, Nat.sub_zero] at hminus
      nlinarith
    have hval : ((q : ZMod P) * -v).val = P - q * v.val % P := by
      rw [mul_neg, ZMod.neg_val, if_neg hqv0, hqv]
    have hL0 : 0 < min L P := by omega
    exact plus_case P hp (u + ((min L P - 1 : ℕ) : ZMod P) * v) (-v) (min L P) q
      (Nat.sqrt (min L P)) S (hS'.trans (minus_to_plus P u v (min L P) hL0)) hL'P
      (neg_ne_zero.mpr hv) hq0 hqm (by omega) hmL hLm (by rw [hval]; omega)
      (by rw [hval]; exact hminus)
