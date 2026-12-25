import OMAStatements.S_mo_491924
import Mathlib

open OMA.S_mo_491924

private lemma cs_fin {r : ℕ} (u v : Fin r → ℝ) :
    (∑ i : Fin r, u i * v i) ^ 2 ≤ (∑ i : Fin r, (u i) ^ 2) * (∑ i : Fin r, (v i) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsub : ∀ i j : Fin r, (u i * v j - u j * v i) ^ 2 =
      (u i) ^ 2 * (v j) ^ 2 - 2 * ((u i * v i) * (u j * v j)) + (u j) ^ 2 * (v i) ^ 2 :=
    fun i j => by ring
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hnn
  have hs1 : (∑ i : Fin r, ∑ j : Fin r, (u i) ^ 2 * (v j) ^ 2) =
      (∑ i : Fin r, (u i) ^ 2) * (∑ j : Fin r, (v j) ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hs2 : (∑ i : Fin r, ∑ j : Fin r, 2 * ((u i * v i) * (u j * v j))) =
      2 * (∑ i : Fin r, u i * v i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hs3 : (∑ i : Fin r, ∑ j : Fin r, (u j) ^ 2 * (v i) ^ 2) =
      (∑ i : Fin r, (u i) ^ 2) * (∑ j : Fin r, (v j) ^ 2) := by
    rw [Finset.sum_comm]; exact hs1
  linarith

private lemma hodgeQ_sub_bilin {r : ℕ} (K L : ℝ × (Fin r → ℝ)) (c : ℝ) :
    let w : ℝ × (Fin r → ℝ) := (L.1 - c * K.1, fun i => L.2 i - c * K.2 i)
    hodgeQ r K w = hodgeQ r K L - c * hodgeQ r K K ∧
    hodgeQ r w w = hodgeQ r L L - 2 * c * hodgeQ r K L + c ^ 2 * hodgeQ r K K := by
  intro w
  constructor
  · unfold hodgeQ; dsimp only [w]
    have hs : (∑ i : Fin r, K.2 i * (L.2 i - c * K.2 i)) =
        (∑ i : Fin r, K.2 i * L.2 i) - c * (∑ i : Fin r, K.2 i * K.2 i) := by
      have ht : ∀ i : Fin r, K.2 i * (L.2 i - c * K.2 i) =
          K.2 i * L.2 i - c * (K.2 i * K.2 i) := fun i => by ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs]; ring
  · unfold hodgeQ; dsimp only [w]
    have hs : (∑ i : Fin r, (L.2 i - c * K.2 i) * (L.2 i - c * K.2 i)) =
        (∑ i : Fin r, L.2 i * L.2 i) - 2 * c * (∑ i : Fin r, K.2 i * L.2 i) +
          c ^ 2 * (∑ i : Fin r, K.2 i * K.2 i) := by
      have ht : ∀ i : Fin r, (L.2 i - c * K.2 i) * (L.2 i - c * K.2 i) =
          L.2 i * L.2 i - 2 * c * (K.2 i * L.2 i) + c ^ 2 * (K.2 i * K.2 i) := fun i => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs]; ring

private lemma hodge_pos_and_rcs {r : ℕ} (K L : ℝ × (Fin r → ℝ))
    (hK : posCone r K) (hL : posCone r L) :
    0 < hodgeQ r K L ∧ hodgeQ r K K * hodgeQ r L L ≤ (hodgeQ r K L) ^ 2 := by
  have hcs := cs_fin K.2 L.2
  have hKs : K.1 ^ 2 - ∑ i : Fin r, (K.2 i) ^ 2 = hodgeQ r K K := by
    unfold hodgeQ; simp_rw [sq]
  have hLs : L.1 ^ 2 - ∑ i : Fin r, (L.2 i) ^ 2 = hodgeQ r L L := by
    unfold hodgeQ; simp_rw [sq]
  have hKs_nn : 0 ≤ ∑ i : Fin r, (K.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLs_nn : 0 ≤ ∑ i : Fin r, (L.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod_lt : (∑ i : Fin r, (K.2 i) ^ 2) * (∑ i : Fin r, (L.2 i) ^ 2) < K.1 ^ 2 * L.1 ^ 2 := by
    nlinarith [hK.1, hL.1]
  have hpos : 0 < hodgeQ r K L := by
    unfold hodgeQ
    have h1 : (∑ i : Fin r, K.2 i * L.2 i) ^ 2 < (K.1 * L.1) ^ 2 := by nlinarith
    have h2 : 0 < K.1 * L.1 := mul_pos hK.2 hL.2
    nlinarith
  have hrcs : hodgeQ r K K * hodgeQ r L L ≤ (hodgeQ r K L) ^ 2 := by
    set c : ℝ := hodgeQ r K L / hodgeQ r K K
    have hKq : 0 < hodgeQ r K K := hK.1
    let w : ℝ × (Fin r → ℝ) := (L.1 - c * K.1, fun i => L.2 i - c * K.2 i)
    obtain ⟨hKw_eq, hww_eq⟩ := hodgeQ_sub_bilin K L c
    have horth : hodgeQ r K w = 0 := by
      rw [hKw_eq]; dsimp only [c]; field_simp [hKq.ne']; ring
    have hw_le : hodgeQ r w w ≤ 0 := by
      unfold hodgeQ at horth ⊢
      have hw0 : K.1 * w.1 = ∑ i : Fin r, K.2 i * w.2 i := by linarith
      have hwcs := cs_fin K.2 w.2
      have hws : (∑ i : Fin r, w.2 i * w.2 i) = ∑ i : Fin r, (w.2 i) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => (sq _).symm
      rw [hws]
      have hK1_pos : 0 < K.1 ^ 2 := sq_pos_of_pos hK.2
      have hK2_lt : (∑ i : Fin r, (K.2 i) ^ 2) < K.1 ^ 2 := by linarith
      have hwnn : 0 ≤ ∑ i : Fin r, (w.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hw0' : K.1 ^ 2 * (w.1 * w.1) ≤ K.1 ^ 2 * ∑ i : Fin r, (w.2 i) ^ 2 := by
        calc K.1 ^ 2 * (w.1 * w.1) = (K.1 * w.1) ^ 2 := by ring
          _ = (∑ i : Fin r, K.2 i * w.2 i) ^ 2 := by rw [hw0]
          _ ≤ (∑ i : Fin r, (K.2 i) ^ 2) * (∑ i : Fin r, (w.2 i) ^ 2) := hwcs
          _ ≤ K.1 ^ 2 * ∑ i : Fin r, (w.2 i) ^ 2 := mul_le_mul_of_nonneg_right hK2_lt.le hwnn
      nlinarith
    have hexp_w : hodgeQ r w w = hodgeQ r L L - (hodgeQ r K L) ^ 2 / hodgeQ r K K := by
      rw [hww_eq]; dsimp only [c]; field_simp [hKq.ne']; ring
    rw [hexp_w, sub_nonpos, le_div_iff₀ hKq] at hw_le
    linarith
  exact ⟨hpos, hrcs⟩

theorem OMA.solution : type_of% @OMA.S_mo_491924.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Reversed Cauchy-Schwarz and proportionality rigidity
    intro r K L hK hL
    obtain ⟨hpos, hrcs⟩ := hodge_pos_and_rcs K L hK hL
    refine ⟨hpos, hrcs, ?_⟩
    constructor
    · intro heq
      set c : ℝ := hodgeQ r K L / hodgeQ r K K
      have hc : 0 < c := div_pos hpos hK.1
      let w : ℝ × (Fin r → ℝ) := (L.1 - c * K.1, fun i => L.2 i - c * K.2 i)
      obtain ⟨hKw_eq, hww_eq⟩ := hodgeQ_sub_bilin K L c
      have horth : hodgeQ r K w = 0 := by
        rw [hKw_eq]; dsimp only [c]; field_simp [hK.1.ne']; ring
      have hw0_eq : hodgeQ r w w = 0 := by
        rw [hww_eq]; dsimp only [c]; field_simp [hK.1.ne']; nlinarith [heq]
      have hws_zero : (∑ i : Fin r, (w.2 i) ^ 2) = 0 := by
        unfold hodgeQ at horth hw0_eq
        have hw0 : K.1 * w.1 = ∑ i : Fin r, K.2 i * w.2 i := by linarith
        have hwcs := cs_fin K.2 w.2
        have hKs : K.1 ^ 2 - ∑ i : Fin r, (K.2 i) ^ 2 = hodgeQ r K K := by
          unfold hodgeQ; simp_rw [sq]
        have hws : (∑ i : Fin r, w.2 i * w.2 i) = ∑ i : Fin r, (w.2 i) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => (sq _).symm
        rw [hws] at hw0_eq
        have hwnn : 0 ≤ ∑ i : Fin r, (w.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : hodgeQ r K K * ∑ i : Fin r, (w.2 i) ^ 2 ≤ 0 := by
          have : K.1 ^ 2 * (w.1 * w.1) = (∑ i : Fin r, K.2 i * w.2 i) ^ 2 := by
            rw [← hw0]; ring
          nlinarith [hK.1]
        nlinarith [hK.1]
      have hw2 : ∀ i : Fin r, L.2 i = c * K.2 i := fun i => by
        have hli := Finset.single_le_sum (f := fun j : Fin r => (w.2 j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hz : w.2 i = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
        exact sub_eq_zero.mp hz
      have hw1 : L.1 = c * K.1 := by
        unfold hodgeQ at hw0_eq
        have : (∑ i : Fin r, w.2 i * w.2 i) = 0 := by
          simpa [sq] using hws_zero
        exact sub_eq_zero.mp (mul_self_eq_zero.mp (by linarith))
      exact ⟨c, hc, Prod.ext hw1 (funext hw2)⟩
    · rintro ⟨c, hc, hL_eq⟩
      rw [hL_eq]; unfold hodgeQ; dsimp only
      have hs1 : (∑ i : Fin r, (c * K.2 i) * (c * K.2 i)) = c ^ 2 * ∑ i : Fin r, K.2 i * K.2 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hs2 : (∑ i : Fin r, K.2 i * (c * K.2 i)) = c * ∑ i : Fin r, K.2 i * K.2 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs1, hs2]; ring
  · -- (2) Convexity of positive cone
    intro r K L a b hK hL ha hb
    obtain ⟨hpos, _⟩ := hodge_pos_and_rcs K L hK hL
    have hexp : hodgeQ r (a * K.1 + b * L.1, fun i => a * K.2 i + b * L.2 i)
        (a * K.1 + b * L.1, fun i => a * K.2 i + b * L.2 i) =
        a ^ 2 * hodgeQ r K K + 2 * a * b * hodgeQ r K L + b ^ 2 * hodgeQ r L L := by
      unfold hodgeQ; dsimp only
      have hs : (∑ i : Fin r, (a * K.2 i + b * L.2 i) * (a * K.2 i + b * L.2 i)) =
          a ^ 2 * (∑ i : Fin r, K.2 i * K.2 i) + 2 * a * b * (∑ i : Fin r, K.2 i * L.2 i) +
            b ^ 2 * (∑ i : Fin r, L.2 i * L.2 i) := by
        have ht : ∀ i : Fin r, (a * K.2 i + b * L.2 i) * (a * K.2 i + b * L.2 i) =
            a ^ 2 * (K.2 i * K.2 i) + 2 * a * b * (K.2 i * L.2 i) + b ^ 2 * (L.2 i * L.2 i) :=
          fun i => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]; ring
    exact ⟨by rw [hexp]; have h1 := hK.1; have h2 := hL.1; positivity, by dsimp only; nlinarith [hK.2, hL.2]⟩
  · -- (3) Complex torus trivial canonical class
    intro r Y; dsimp only
    exact ⟨by unfold hodgeQ; simp, by unfold hodgeQ; simp,
      fun h => by unfold posCone hodgeQ at h; simp at h,
      by unfold posCone hodgeQ; norm_num⟩
  · -- (4) Nakai-Moishezon scaling homogeneity
    intro m I d hm hd
    exact mul_pos_iff_of_pos_left (pow_pos hm d)
