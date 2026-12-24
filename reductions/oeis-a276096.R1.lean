import OMAStatements.S_oeis_a276096

/-!
It suffices to work at powers of two. Removing an extreme point preserves all
holes of the remaining configuration. An empty convex island of m points
contributes all binomial(m,5) pentagons, so the lower-bound step need only
consider configurations in which every such island contributes fewer than
the square of the number of points.

Credit: @nixhound
-/

namespace OMA.R_oeis_a276096_R1

open OMA.S_oeis_a276096 Finset Filter Asymptotics

/-- Upper-bound constructions, required only at sufficiently large dyadic sizes. -/
def H1 : Prop := ∃ C K : ℕ, ∀ k ≥ K, ∃ P : Finset (ℝ × ℝ),
  P.card = 2^k ∧ GenPos P ∧ holes P ≤ C * P.card^2

/-- Quadratic lower bound at dyadic sizes in the absence of a large empty convex island. -/
def H2 : Prop := ∃ D K : ℕ, ∀ k ≥ K, ∀ P : Finset (ℝ × ℝ),
  P.card = 2^k → GenPos P →
  (∀ Q ⊆ P, ConvexIndependent ℝ (fun x : Q => (x : ℝ × ℝ)) →
    (∀ x ∈ P, x ∈ convexHull ℝ (Q : Set (ℝ × ℝ)) → x ∈ Q) →
    Q.card.choose 5 < P.card^2) → P.card^2 ≤ D * holes P

lemma hole_set_finite (P : Finset (ℝ × ℝ)) :
    {S | IsHole5 P S}.Finite := by
  apply P.powerset.finite_toSet.subset
  intro S h
  exact mem_powerset.mpr h.1

lemma island_count {P Q : Finset (ℝ × ℝ)} (hQP : Q ⊆ P)
    (hc : ConvexIndependent ℝ (fun x : Q => (x : ℝ × ℝ)))
    (hem : ∀ x ∈ P, x ∈ convexHull ℝ (Q : Set (ℝ × ℝ)) → x ∈ Q) :
    Q.card.choose 5 ≤ holes P := by
  classical
  rw [← card_powersetCard, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (hole_set_finite P)
  intro S hS
  obtain ⟨hs,h5⟩ := mem_powersetCard.mp hS
  have hsub : (S : Set (ℝ × ℝ)) ⊆ (Q : Set (ℝ × ℝ)) := fun _ hx => hs hx
  refine ⟨hs.trans hQP,h5,hc.mono hsub,?_⟩
  intro x hx hxs hcv
  have hxQ := hem x hx (convexHull_mono hsub hcv)
  exact hxs ((convexIndependent_set_iff_inter_convexHull_subset.mp hc) _ hsub ⟨hxQ,hcv⟩)

lemma trim_one {P : Finset (ℝ × ℝ)} (hne : P.Nonempty) (hgp : GenPos P) :
    ∃ Q : Finset (ℝ × ℝ), Q.card + 1 = P.card ∧ GenPos Q ∧ holes Q ≤ holes P := by
  classical
  let V := convexHull ℝ (P : Set (ℝ × ℝ))
  have hv : V.Nonempty := hne.to_set.mono (subset_convexHull ℝ _)
  have hc : IsCompact V := P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨x,hx⟩ := hc.extremePoints_nonempty hv
  have hxp : x ∈ P := extremePoints_convexHull_subset hx
  have hmiss := ((show Convex ℝ V from convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
  refine ⟨P.erase x,card_erase_add_one hxp,fun S h => hgp S (h.trans (erase_subset ..)),?_⟩
  apply Set.ncard_le_ncard _ (hole_set_finite P)
  intro S h
  obtain ⟨hS,h5,hci,hem⟩ := h
  refine ⟨hS.trans (erase_subset ..),h5,hci,?_⟩
  intro y hyp hys hcv
  by_cases he : y=x
  · subst y
    apply hmiss
    apply convexHull_mono (t := V \ {x}) _ hcv
    intro z hz
    obtain ⟨hzx,hzp⟩ := mem_erase.mp (hS hz)
    exact ⟨subset_convexHull ℝ _ hzp,hzx⟩
  · exact hem y (mem_erase.mpr ⟨he,hyp⟩) hys hcv

lemma trim (m : ℕ) (P : Finset (ℝ × ℝ)) (h : m ≤ P.card) (hg : GenPos P) :
    ∃ Q : Finset (ℝ × ℝ), Q.card = m ∧ GenPos Q ∧ holes Q ≤ holes P := by
  induction e : P.card using Nat.strong_induction_on generalizing P with
  | h t ih =>
    by_cases he : m = t
    · exact ⟨P,e.trans he.symm,hg,le_rfl⟩
    obtain ⟨R,hr,hrg,hh⟩ := trim_one (card_pos.mp (by omega)) hg
    obtain ⟨Q,hq,hqg,hqh⟩ := ih R.card (by omega) R (by omega) hrg rfl
    exact ⟨Q,hq,hqg,hqh.trans hh⟩

lemma all_dyadic_lower {D K : ℕ} (h : ∀ k ≥ K, ∀ P : Finset (ℝ × ℝ),
    P.card = 2^k → GenPos P →
    (∀ Q ⊆ P, ConvexIndependent ℝ (fun x : Q => (x : ℝ × ℝ)) →
      (∀ x ∈ P, x ∈ convexHull ℝ (Q : Set (ℝ × ℝ)) → x ∈ Q) →
      Q.card.choose 5 < P.card^2) → P.card^2 ≤ D * holes P)
    {k : ℕ} (hk : K ≤ k) {P : Finset (ℝ × ℝ)} (hp : P.card = 2^k) (hg : GenPos P) :
    P.card^2 ≤ (D+1)*holes P := by
  by_cases hall : ∀ Q ⊆ P, ConvexIndependent ℝ (fun x : Q => (x : ℝ × ℝ)) →
      (∀ x ∈ P, x ∈ convexHull ℝ (Q : Set (ℝ × ℝ)) → x ∈ Q) →
      Q.card.choose 5 < P.card^2
  · exact (h k hk P hp hg hall).trans (Nat.mul_le_mul_right _ (by omega))
  · push Not at hall
    obtain ⟨Q,hQP,hc,hem,hbig⟩ := hall
    exact (hbig.trans (island_count hQP hc hem)).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276096.main := by
  rintro ⟨C,K,upper⟩ ⟨D,J,lower⟩
  have bounds : ∀ᶠ n : ℕ in atTop, a n ≤ (4*C)*n^2 ∧ n^2 ≤ (4*(D+1))*a n := by
    filter_upwards [eventually_ge_atTop (2^(max K J))] with n hn
    let k := Nat.log 2 n
    have hk : max K J ≤ k := Nat.le_log_of_pow_le (by decide) hn
    have hn0 : n ≠ 0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn |>.ne'
    have hlo : 2^k ≤ n := Nat.pow_log_le_self _ hn0
    have hhi : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
    obtain ⟨P,hP,hg,hu⟩ := upper (k+1) (by omega)
    obtain ⟨Q,hQ,hQg,hQP⟩ := trim n P (by omega) hg
    let S : Set ℕ := {t | ∃ R : Finset (ℝ × ℝ), R.card = n ∧ GenPos R ∧ holes R = t}
    have hmem : holes Q ∈ S := ⟨Q,hQ,hQg,rfl⟩
    have amin : a n ∈ S := Nat.sInf_mem ⟨_,hmem⟩
    obtain ⟨R,hR,hRg,hr⟩ := amin
    obtain ⟨T,hT,hTg,hTR⟩ := trim (2^k) R (hR ▸ hlo) hRg
    have htl := all_dyadic_lower lower (by omega : J ≤ k) hT hTg
    rw [hT] at htl
    rw [hP,pow_succ 2 k] at hu
    rw [pow_succ] at hhi
    constructor
    · refine (Nat.sInf_le hmem).trans (hQP.trans (hu.trans ?_))
      nlinarith [Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlo 2)]
    · have hscale := Nat.pow_le_pow_left hhi.le 2
      have hh := Nat.mul_le_mul_left (D+1) hTR
      rw [hr] at hh
      nlinarith
  constructor
  · apply isBigO_iff.mpr
    refine ⟨(4*C : ℕ),bounds.mono (fun n h => ?_)⟩
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact_mod_cast h.1
  · apply isBigO_iff.mpr
    refine ⟨(4*(D+1) : ℕ),bounds.mono (fun n h => ?_)⟩
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact_mod_cast h.2

end OMA.R_oeis_a276096_R1
