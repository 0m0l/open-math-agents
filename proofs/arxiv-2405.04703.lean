import OMAStatements.S_arxiv_2405_04703

open Filter
open scoped BigOperators Topology
open Finset renaming univ → U, mem_erase → me, mem_univ → MU, add_sum_erase → AE,
  sum_eq_zero → SZ, mem_filter → mf, card_erase_of_mem → CE, sum_congr → SC,
  sum_const → SCT, card_pos → CP, card_fin → CF

namespace OMA.P_arxiv_2405_04703

open OMA.S_arxiv_2405_04703 renaming lazyMass → L, transportDistance → T, HasEdgeCurvature → EC, BonnetMyersSharpDiameterTwo → BM

section Helpers

variable {n : ℕ}

private lemma Ls (G : SimpleGraph (Fin n)) (x : Fin n) (p : ℝ) :
    L G x p x = p := by
  unfold L
  simp

private lemma La (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x z : Fin n} (hxz : G.Adj x z) (p : ℝ) :
    L G x p z = (1 - p) / ((U.filter (G.Adj x)).card : ℝ) := by
  have hne : z ≠ x := (G.ne_of_adj hxz).symm
  unfold L
  simp only [hne, ↓reduceIte, hxz]
  congr 2
  congr 1
  exact Finset.filter_congr_decidable _ _ _

private lemma Lo (G : SimpleGraph (Fin n)) {x z : Fin n}
    (hne : z ≠ x) (hnadj : ¬ G.Adj x z) (p : ℝ) :
    L G x p z = 0 := by
  unfold L
  simp [hne, hnadj]

private lemma Ln (G : SimpleGraph (Fin n)) (x : Fin n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Fin n) :
    0 ≤ L G x p z := by
  classical
  by_cases hzx : z = x
  · subst hzx; rw [Ls]; exact hp0
  · by_cases hxz : G.Adj x z
    · rw [La G hxz]
      exact div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)
    · rw [Lo G hzx hxz]

private lemma cnp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y : Fin n} (hxy : G.Adj x y) :
    0 < (U.filter (G.Adj x)).card := by
  exact CP.mpr ⟨y, mf.mpr ⟨MU y, hxy⟩⟩

private lemma SML (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (φ : Fin n → ℝ) (x : Fin n) (p : ℝ) :
    (∑ z, φ z * L G x p z) =
      p * φ x + ((1 - p) / ((U.filter (G.Adj x)).card : ℝ)) *
        (∑ u ∈ U.filter (G.Adj x), φ u) := by
  rw [← AE _ _ (MU x)]
  rw [Ls, mul_comm (φ x) p]
  congr 1
  have hsum :
      (∑ z ∈ U.erase x, φ z * L G x p z) =
        ∑ z ∈ U.erase x,
          if G.Adj x z then ((1 - p) / ((U.filter (G.Adj x)).card : ℝ)) * φ z else 0 := by
    refine SC rfl fun z hz => ?_
    have hzx : z ≠ x := (me.mp hz).1
    by_cases hxz : G.Adj x z
    · simp only [hxz, ↓reduceIte, La G hxz, mul_comm]
    · simp only [hxz, ↓reduceIte, Lo G hzx hxz, mul_zero]
  rw [hsum, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine SC ?_ (fun _ _ => rfl)
  ext z
  simp only [mf, me, MU, and_true, true_and,
    and_iff_right_iff_imp]
  intro hxz
  exact (G.ne_of_adj hxz).symm

private lemma SL (G : SimpleGraph (Fin n)) {x y : Fin n}
    (hxy : G.Adj x y) (p : ℝ) :
    (∑ z, L G x p z) = 1 := by
  classical
  have h1 := SML G (fun _ => (1 : ℝ)) x p
  simp only [one_mul, mul_one, SCT, nsmul_eq_mul] at h1
  have hpos : (0 : ℝ) < ((U.filter (G.Adj x)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy)
  rw [h1, div_mul_cancel₀ _ hpos.ne']
  ring

private lemma Tle (G : SimpleGraph (Fin n))
    {μ ν : Fin n → ℝ} {plan : Fin n → Fin n → ℝ}
    (hnn : ∀ a b, 0 ≤ plan a b)
    (hrow : ∀ a, (∑ b, plan a b) = μ a)
    (hcol : ∀ b, (∑ a, plan a b) = ν b) :
    T G μ ν ≤ ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b := by
  unfold T
  refine csInf_le ?_ ⟨plan, hnn, hrow, hcol, rfl⟩
  refine ⟨0, ?_⟩
  rintro cost ⟨π, hπnn, _, _, rfl⟩
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (Nat.cast_nonneg _) (hπnn a b)

private lemma Tlip (G : SimpleGraph (Fin n))
    {μ ν : Fin n → ℝ}
    (hμnn : ∀ a, 0 ≤ μ a) (hνnn : ∀ b, 0 ≤ ν b)
    (hμ1 : (∑ a, μ a) = 1) (hν1 : (∑ b, ν b) = 1)
    (φ : Fin n → ℝ) (hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ)) :
    (∑ a, φ a * (μ a - ν a)) ≤ T G μ ν := by
  unfold T
  refine le_csInf ?_ ?_
  · refine ⟨∑ a, ∑ b, (G.dist a b : ℝ) * (μ a * ν b), fun a b => μ a * ν b,
      fun a b => mul_nonneg (hμnn a) (hνnn b), ?_, ?_, rfl⟩
    · intro a
      rw [← Finset.mul_sum, hν1, mul_one]
    · intro b
      rw [← Finset.sum_mul, hμ1, one_mul]
  · rintro cost ⟨π, hπnn, hrow, hcol, rfl⟩
    calc
      ∑ a, φ a * (μ a - ν a)
          = (∑ a, φ a * μ a) - (∑ b, φ b * ν b) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ a, φ a * ∑ b, π a b) - (∑ b, φ b * ∑ a, π a b) := by
            simp only [hrow, hcol]
      _ = (∑ a, ∑ b, φ a * π a b) - (∑ a, ∑ b, φ b * π a b) := by
            simp only [Finset.mul_sum]
            congr 1
            exact Finset.sum_comm
      _ = ∑ a, ∑ b, (φ a - φ b) * π a b := by
            simp only [← Finset.sum_sub_distrib, sub_mul]
      _ ≤ ∑ a, ∑ b, (G.dist a b : ℝ) * π a b := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            exact mul_le_mul_of_nonneg_right (hlip a b) (hπnn a b)

private lemma Tc (G : SimpleGraph (Fin n)) (μ ν : Fin n → ℝ) :
    T G μ ν = T G ν μ := by
  unfold T
  congr 1
  ext cost
  constructor
  · rintro ⟨π, hnn, hrow, hcol, rfl⟩
    refine ⟨fun a b => π b a, fun a b => hnn b a, hcol, hrow, ?_⟩
    rw [Finset.sum_comm]
    refine SC rfl fun a _ => SC rfl fun b _ => ?_
    rw [G.dist_comm]
  · rintro ⟨π, hnn, hrow, hcol, rfl⟩
    refine ⟨fun a b => π b a, fun a b => hnn b a, hcol, hrow, ?_⟩
    rw [Finset.sum_comm]
    refine SC rfl fun a _ => SC rfl fun b _ => ?_
    rw [G.dist_comm]

private lemma HES (G : SimpleGraph (Fin n)) {x y : Fin n} {k : ℝ}
    (h : EC G x y k) : EC G y x k := by
  simpa only [EC, Tc G (L G y _) (L G x _)] using h

private lemma nhds : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
  exact ⟨by norm_num, le_rfl⟩

private lemma MPI (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y : Fin n} (hxy : G.Adj x y) {k : ℝ} (hk1 : 1 ≤ k) (hcurv : EC G x y k)
    (φ : Fin n → ℝ) (hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ)) (hdiff : φ x - φ y = 1) :
    (∑ u ∈ U.filter (G.Adj x), φ u) / ((U.filter (G.Adj x)).card : ℝ) ≤
      (∑ v ∈ U.filter (G.Adj y), φ v) / ((U.filter (G.Adj y)).card : ℝ) := by
  set Sx : ℝ :=
    (∑ u ∈ U.filter (G.Adj x), φ u) / ((U.filter (G.Adj x)).card : ℝ)
  set Sy : ℝ :=
    (∑ v ∈ U.filter (G.Adj y), φ v) / ((U.filter (G.Adj y)).card : ℝ)
  have hle : ∀ᶠ p : ℝ in 𝓝[Set.Ico (0 : ℝ) 1] 1,
      (1 - T G (L G x p) (L G y p)) / (1 - p) ≤ 1 - (Sx - Sy) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p < 1 := hp.2
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    have hW := Tlip G
      (Ln G x hp0 hp1.le)
      (Ln G y hp0 hp1.le)
      (SL G hxy p)
      (SL G hxy.symm p)
      φ hlip
    have hcalc : (∑ a, φ a * (L G x p a - L G y p a)) = p + (1 - p) * (Sx - Sy) := by
      simp only [mul_sub, Finset.sum_sub_distrib, SML]
      have h1 :
          ((1 - p) / ((U.filter (G.Adj x)).card : ℝ)) *
            (∑ u ∈ U.filter (G.Adj x), φ u) = (1 - p) * Sx := by
        simp only [Sx]; ring
      have h2 :
          ((1 - p) / ((U.filter (G.Adj y)).card : ℝ)) *
            (∑ v ∈ U.filter (G.Adj y), φ v) = (1 - p) * Sy := by
        simp only [Sy]; ring
      rw [h1, h2]
      linear_combination p * hdiff
    rw [hcalc] at hW
    rw [div_le_iff₀ h1mp]
    nlinarith
  have : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := nhds
  have hk_le : k ≤ 1 - (Sx - Sy) := le_of_tendsto hcurv hle
  linarith

private lemma D {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {a b : Fin n} (hne : a ≠ b) : (1 : ℝ) ≤ (G.dist a b : ℝ) := by
  exact_mod_cast hconn.pos_dist_of_ne hne

private lemma D2 {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {a b : Fin n} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : (2 : ℝ) ≤ (G.dist a b : ℝ) := by
  exact_mod_cast hconn.one_lt_dist_of_ne_of_not_adj hne hnadj

private lemma upn {G : SimpleGraph (Fin n)}
    (hconn : G.Connected)
    (hbm : ∀ u v, G.Adj u v → ∃ k : ℝ, 1 ≤ k ∧ EC G u v k)
    {x y z₁ z₂ : Fin n}
    (hxy : G.Adj x y) (hz1y : G.Adj y z₁) (hz2y : G.Adj y z₂)
    (hz1x : z₁ ≠ x) (hz2x : z₂ ≠ x) (hn1 : ¬ G.Adj x z₁) (hn2 : ¬ G.Adj x z₂) :
    z₁ = z₂ := by
  classical
  by_contra hne
  obtain ⟨k, hk1, hcurv⟩ := hbm x y hxy
  let φ : Fin n → ℝ := fun w => if w = x then 1 else if w = z₁ ∨ w = z₂ then -1 else 0
  have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · dsimp only [φ]
      split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
      · linarith [D hconn hab]
      · have hdist : (2 : ℝ) ≤ (G.dist a b : ℝ) := by
          subst ha1
          rcases hb2 with rfl | rfl
          · exact D2 hconn hz1x.symm hn1
          · exact D2 hconn hz2x.symm hn2
        linarith
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  have hyz1 : y ≠ z₁ := G.ne_of_adj hz1y
  have hyz2 : y ≠ z₂ := G.ne_of_adj hz2y
  have hdiff : φ x - φ y = 1 := by
    simp [φ, hyx, hyz1, hyz2]
  have hineq := MPI G hxy hk1 hcurv φ hlip hdiff
  have hsumx : (∑ u ∈ U.filter (G.Adj x), φ u) = 0 := by
    refine SZ fun u hu => ?_
    have hxu : G.Adj x u := (mf.mp hu).2
    have hux : u ≠ x := (G.ne_of_adj hxu).symm
    have huz1 : u ≠ z₁ := fun h => hn1 (h ▸ hxu)
    have huz2 : u ≠ z₂ := fun h => hn2 (h ▸ hxu)
    simp [φ, hux, huz1, huz2]
  have hsumy : (∑ v ∈ U.filter (G.Adj y), φ v) = -1 := by
    have hmemx : x ∈ U.filter (G.Adj y) :=
      mf.mpr ⟨MU x, hxy.symm⟩
    have hmem1 : z₁ ∈ (U.filter (G.Adj y)).erase x :=
      me.mpr ⟨hz1x, mf.mpr ⟨MU z₁, hz1y⟩⟩
    have hmem2 : z₂ ∈ ((U.filter (G.Adj y)).erase x).erase z₁ :=
      me.mpr ⟨Ne.symm hne, me.mpr
        ⟨hz2x, mf.mpr ⟨MU z₂, hz2y⟩⟩⟩
    rw [← AE _ _ hmemx, ← AE _ _ hmem1,
      ← AE _ _ hmem2]
    have hrest :
        (∑ v ∈ (((U.filter (G.Adj y)).erase x).erase z₁).erase z₂, φ v) = 0 := by
      refine SZ fun v hv => ?_
      have hv2 : v ≠ z₂ := (me.mp hv).1
      have hv1 : v ≠ z₁ := (me.mp (me.mp hv).2).1
      have hvx : v ≠ x := (me.mp (me.mp (me.mp hv).2).2).1
      simp [φ, hvx, hv1, hv2]
    rw [hrest]
    simp [φ, hz1x, hz2x]
  rw [hsumx, hsumy, zero_div] at hineq
  have hpos : (0 : ℝ) < ((U.filter (G.Adj y)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy.symm)
  have hneg : (-1 : ℝ) / ((U.filter (G.Adj y)).card : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hpos
  linarith

private lemma dls {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hbm : ∀ u v, G.Adj u v → ∃ k : ℝ, 1 ≤ k ∧ EC G u v k)
    {x y u : Fin n}
    (hxy : G.Adj x y)
    (hlt : (U.filter (G.Adj x)).card < (U.filter (G.Adj y)).card)
    (hxu : G.Adj x u) (huy : u ≠ y) :
    G.Adj y u := by
  by_contra hnyu
  obtain ⟨k, hk1, hcurv⟩ := hbm x y hxy
  let φ : Fin n → ℝ := fun w => if w = x ∨ w = u then 1 else 0
  have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · dsimp only [φ]
      split_ifs <;> linarith [D hconn hab]
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  have hdiff : φ x - φ y = 1 := by
    simp [φ, hyx, huy.symm]
  have hineq := MPI G hxy hk1 hcurv φ hlip hdiff
  have hsumx : (∑ w ∈ U.filter (G.Adj x), φ w) = 1 := by
    have hmemu : u ∈ U.filter (G.Adj x) :=
      mf.mpr ⟨MU u, hxu⟩
    rw [← AE _ _ hmemu]
    have hrest : (∑ w ∈ (U.filter (G.Adj x)).erase u, φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwu : w ≠ u := (me.mp hw).1
      have hxw : G.Adj x w := (mf.mp (me.mp hw).2).2
      have hwx : w ≠ x := (G.ne_of_adj hxw).symm
      simp [φ, hwx, hwu]
    rw [hrest]
    simp [φ]
  have hsumy : (∑ w ∈ U.filter (G.Adj y), φ w) = 1 := by
    have hmemx : x ∈ U.filter (G.Adj y) :=
      mf.mpr ⟨MU x, hxy.symm⟩
    rw [← AE _ _ hmemx]
    have hrest : (∑ w ∈ (U.filter (G.Adj y)).erase x, φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwx : w ≠ x := (me.mp hw).1
      have hyw : G.Adj y w := (mf.mp (me.mp hw).2).2
      have hwu : w ≠ u := fun h => hnyu (h ▸ hyw)
      simp [φ, hwx, hwu]
    rw [hrest]
    simp [φ]
  rw [hsumx, hsumy] at hineq
  have hdx_pos : (0 : ℝ) < ((U.filter (G.Adj x)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy)
  have hdy_pos : (0 : ℝ) < ((U.filter (G.Adj y)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy.symm)
  have hltR : ((U.filter (G.Adj x)).card : ℝ) <
      ((U.filter (G.Adj y)).card : ℝ) := by exact_mod_cast hlt
  have hgt : (1 : ℝ) / ((U.filter (G.Adj y)).card : ℝ) <
      (1 : ℝ) / ((U.filter (G.Adj x)).card : ℝ) :=
    one_div_lt_one_div_of_lt hdx_pos hltR
  linarith

private lemma dpa {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hbm : ∀ u v, G.Adj u v → ∃ k : ℝ, 1 ≤ k ∧ EC G u v k)
    {x y z u : Fin n}
    (hxy : G.Adj x y)
    (hlt : (U.filter (G.Adj x)).card < (U.filter (G.Adj y)).card)
    (hyz : G.Adj y z) (hzx : z ≠ x) (hnxz : ¬ G.Adj x z)
    (hxu : G.Adj x u) (huy : u ≠ y) :
    G.Adj u z := by
  by_contra hnuz
  have hyu : G.Adj y u := dls hconn hbm hxy hlt hxu huy
  have hux : u ≠ x := (G.ne_of_adj hxu).symm
  have huz : u ≠ z := fun h => hnxz (h ▸ hxu)
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  have hyz_ne : y ≠ z := G.ne_of_adj hyz
  obtain ⟨k, hk1, hcurv⟩ := hbm x y hxy
  let φ : Fin n → ℝ := fun w => if w = x ∨ w = u then 1 else if w = z then -1 else 0
  have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · dsimp only [φ]
      split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
      · linarith [D hconn hab]
      · have hdist : (2 : ℝ) ≤ (G.dist a b : ℝ) := by
          subst hb2
          rcases ha1 with rfl | rfl
          · exact D2 hconn hzx.symm hnxz
          · exact D2 hconn huz hnuz
        linarith
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
  have hdiff : φ x - φ y = 1 := by
    simp [φ, hyx, huy.symm, hyz_ne]
  have hineq := MPI G hxy hk1 hcurv φ hlip hdiff
  have hsumx : (∑ w ∈ U.filter (G.Adj x), φ w) = 1 := by
    have hmemu : u ∈ U.filter (G.Adj x) :=
      mf.mpr ⟨MU u, hxu⟩
    rw [← AE _ _ hmemu]
    have hrest : (∑ w ∈ (U.filter (G.Adj x)).erase u, φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwu : w ≠ u := (me.mp hw).1
      have hxw : G.Adj x w := (mf.mp (me.mp hw).2).2
      have hwx : w ≠ x := (G.ne_of_adj hxw).symm
      have hwz : w ≠ z := fun h => hnxz (h ▸ hxw)
      simp [φ, hwx, hwu, hwz]
    rw [hrest]
    simp [φ]
  have hsumy : (∑ w ∈ U.filter (G.Adj y), φ w) = 1 := by
    have hmemx : x ∈ U.filter (G.Adj y) :=
      mf.mpr ⟨MU x, hxy.symm⟩
    have hmemu : u ∈ (U.filter (G.Adj y)).erase x :=
      me.mpr ⟨hux, mf.mpr ⟨MU u, hyu⟩⟩
    have hmemz : z ∈ ((U.filter (G.Adj y)).erase x).erase u :=
      me.mpr ⟨huz.symm, me.mpr
        ⟨hzx, mf.mpr ⟨MU z, hyz⟩⟩⟩
    rw [← AE _ _ hmemx, ← AE _ _ hmemu,
      ← AE _ _ hmemz]
    have hrest :
        (∑ w ∈ (((U.filter (G.Adj y)).erase x).erase u).erase z, φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwz : w ≠ z := (me.mp hw).1
      have hwu : w ≠ u := (me.mp (me.mp hw).2).1
      have hwx : w ≠ x := (me.mp (me.mp (me.mp hw).2).2).1
      simp [φ, hwx, hwu, hwz]
    rw [hrest]
    simp [φ, hzx, huz.symm]
  rw [hsumx, hsumy] at hineq
  have hdx_pos : (0 : ℝ) < ((U.filter (G.Adj x)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy)
  have hltR : ((U.filter (G.Adj x)).card : ℝ) <
      ((U.filter (G.Adj y)).card : ℝ) := by exact_mod_cast hlt
  have hgt : (1 : ℝ) / ((U.filter (G.Adj y)).card : ℝ) <
      (1 : ℝ) / ((U.filter (G.Adj x)).card : ℝ) :=
    one_div_lt_one_div_of_lt hdx_pos hltR
  linarith

private lemma pna {G : SimpleGraph (Fin n)}
    (hconn : G.Connected)
    (hbm : ∀ u v, G.Adj u v → ∃ k : ℝ, 1 ≤ k ∧ EC G u v k)
    {x y x' y' : Fin n}
    (hxy : G.Adj x y)
    (hxx' : G.Adj x x') (hx'y : x' ≠ y) (hnyx' : ¬ G.Adj y x')
    (hyy' : G.Adj y y') (hy'x : y' ≠ x) (hnxy' : ¬ G.Adj x y') :
    G.Adj x' y' := by
  classical
  by_contra hnx'y'
  have hx'y'_ne : x' ≠ y' := fun h => hnxy' (h ▸ hxx')
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  have hyy'_ne : y ≠ y' := G.ne_of_adj hyy'
  obtain ⟨k, hk1, hcurv⟩ := hbm x y hxy
  let φ : Fin n → ℝ := fun w => if w = x ∨ w = x' then 1 else if w = y' then -1 else 0
  have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · dsimp only [φ]
      split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
      · linarith [D hconn hab]
      · have hdist : (2 : ℝ) ≤ (G.dist a b : ℝ) := by
          subst hb2
          rcases ha1 with rfl | rfl
          · exact D2 hconn hy'x.symm hnxy'
          · exact D2 hconn hx'y'_ne hnx'y'
        linarith
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
      · linarith [D hconn hab]
  have hdiff : φ x - φ y = 1 := by
    simp [φ, hyx, hx'y.symm, hyy'_ne]
  have hineq := MPI G hxy hk1 hcurv φ hlip hdiff
  have hsumx : (∑ w ∈ U.filter (G.Adj x), φ w) = 1 := by
    have hmem : x' ∈ U.filter (G.Adj x) :=
      mf.mpr ⟨MU x', hxx'⟩
    rw [← AE _ _ hmem]
    have hrest : (∑ w ∈ (U.filter (G.Adj x)).erase x', φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwx' : w ≠ x' := (me.mp hw).1
      have hxw : G.Adj x w := (mf.mp (me.mp hw).2).2
      have hwx : w ≠ x := (G.ne_of_adj hxw).symm
      have hwy' : w ≠ y' := fun h => hnxy' (h ▸ hxw)
      simp [φ, hwx, hwx', hwy']
    rw [hrest]
    simp [φ]
  have hsumy : (∑ w ∈ U.filter (G.Adj y), φ w) = 0 := by
    have hmemx : x ∈ U.filter (G.Adj y) :=
      mf.mpr ⟨MU x, hxy.symm⟩
    have hmemy' : y' ∈ (U.filter (G.Adj y)).erase x :=
      me.mpr ⟨hy'x, mf.mpr ⟨MU y', hyy'⟩⟩
    rw [← AE _ _ hmemx, ← AE _ _ hmemy']
    have hrest : (∑ w ∈ ((U.filter (G.Adj y)).erase x).erase y', φ w) = 0 := by
      refine SZ fun w hw => ?_
      have hwy' : w ≠ y' := (me.mp hw).1
      have hwx : w ≠ x := (me.mp (me.mp hw).2).1
      have hyw : G.Adj y w :=
        (mf.mp (me.mp (me.mp hw).2).2).2
      have hwx' : w ≠ x' := fun h => hnyx' (h ▸ hyw)
      simp [φ, hwx, hwx', hwy']
    rw [hrest]
    simp [φ, hy'x, hx'y'_ne.symm]
  rw [hsumx, hsumy, zero_div] at hineq
  have hdx_pos : (0 : ℝ) < ((U.filter (G.Adj x)).card : ℝ) :=
    Nat.cast_pos.mpr (cnp G hxy)
  have hpos : (0 : ℝ) < 1 / ((U.filter (G.Adj x)).card : ℝ) :=
    div_pos zero_lt_one hdx_pos
  linarith

private lemma emd {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {u v : Fin n} (hdist : G.dist u v = 2) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [hdist] at hp
  cases p with
  | nil => simp at hp
  | cons h1 p1 =>
    cases p1 with
    | nil => simp at hp
    | cons h2 p2 =>
      cases p2 with
      | nil => exact ⟨_, h1, h2⟩
      | cons _ _ => simp at hp

private lemma forward_dir (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hdiam : G.diam = 2)
    (hbm : BM G) :
    ∀ x z₁ z₂, x ≠ z₁ → x ≠ z₂ → ¬ G.Adj x z₁ → ¬ G.Adj x z₂ → z₁ = z₂ := by
  classical
  have hge1 := hbm.1
  intro x z₁ z₂ hxz1 hxz2 hnxz1 hnxz2
  by_contra hz12
  have hediam_ne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hd1 : G.dist x z₁ = 2 := by
    have hle : G.dist x z₁ ≤ 2 := hdiam ▸ G.dist_le_diam hediam_ne
    have hgt : 1 < G.dist x z₁ := hconn.one_lt_dist_of_ne_of_not_adj hxz1 hnxz1
    omega
  have hd2 : G.dist x z₂ = 2 := by
    have hle : G.dist x z₂ ≤ 2 := hdiam ▸ G.dist_le_diam hediam_ne
    have hgt : 1 < G.dist x z₂ := hconn.one_lt_dist_of_ne_of_not_adj hxz2 hnxz2
    omega
  obtain ⟨u₁, hxu1, hu1z1⟩ := emd hconn hd1
  obtain ⟨u₂, hxu2, hu2z2⟩ := emd hconn hd2
  have hnu1z2 : ¬ G.Adj u₁ z₂ := fun hu1z2 =>
    hz12 (upn hconn hge1 hxu1 hu1z1 hu1z2 hxz1.symm hxz2.symm hnxz1 hnxz2)
  have hnu2z1 : ¬ G.Adj u₂ z₁ := fun hu2z1 =>
    hz12 (upn hconn hge1 hxu2 hu2z1 hu2z2 hxz1.symm hxz2.symm hnxz1 hnxz2)
  have hu12 : u₁ ≠ u₂ := fun h => hnu2z1 (h ▸ hu1z1)
  have hu1u2 : G.Adj u₁ u₂ := by
    by_contra hnu1u2
    exact hnu2z1 (pna hconn hge1 hxu1 hxu2 hu12.symm hnu1u2 hu1z1 hxz1.symm hnxz1)
  have hdeg_eq : (U.filter (G.Adj x)).card = (U.filter (G.Adj u₁)).card := by
    rcases lt_trichotomy (U.filter (G.Adj x)).card
        (U.filter (G.Adj u₁)).card with hlt | heq | hgt
    · exact False.elim (hnu2z1 (dpa hconn hge1 hxu1 hlt
        hu1z1 hxz1.symm hnxz1 hxu2 hu12.symm))
    · exact heq
    · exact False.elim (hnxz1 (dls hconn hge1 hxu1.symm hgt hu1z1 hxz1.symm))
  have hex_w : ∃ w, G.Adj x w ∧ w ≠ u₁ ∧ ¬ G.Adj u₁ w := by
    let Sx := (U.filter (G.Adj x)).erase u₁
    let Su := (U.filter (G.Adj u₁)).erase x
    have hcard : Sx.card = Su.card := by
      have hu1_mem : u₁ ∈ U.filter (G.Adj x) :=
        mf.mpr ⟨MU u₁, hxu1⟩
      have hx_mem : x ∈ U.filter (G.Adj u₁) :=
        mf.mpr ⟨MU x, hxu1.symm⟩
      simp only [Sx, Su, CE hu1_mem, CE hx_mem, hdeg_eq]
    have hnsub : ¬ Sx ⊆ Su := by
      intro hsub
      have heq_set : Sx = Su := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hz1_in : z₁ ∈ Su :=
        me.mpr ⟨hxz1.symm, mf.mpr ⟨MU z₁, hu1z1⟩⟩
      rw [← heq_set] at hz1_in
      exact hnxz1 (mf.mp (me.mp hz1_in).2).2
    obtain ⟨w, hwSx, hwSu⟩ := Finset.not_subset.mp hnsub
    have hwu1 : w ≠ u₁ := (me.mp hwSx).1
    have hxw : G.Adj x w := (mf.mp (me.mp hwSx).2).2
    have hwx : w ≠ x := (G.ne_of_adj hxw).symm
    have hnu1w : ¬ G.Adj u₁ w := fun hu1w =>
      hwSu (me.mpr ⟨hwx, mf.mpr ⟨MU w, hu1w⟩⟩)
    exact ⟨w, hxw, hwu1, hnu1w⟩
  obtain ⟨w, hxw, hwu1, hnu1w⟩ := hex_w
  have hwz1 : G.Adj w z₁ :=
    pna hconn hge1 hxu1 hxw hwu1 hnu1w hu1z1 hxz1.symm hnxz1
  have hnwz2 : ¬ G.Adj w z₂ := fun hwz2 =>
    hz12 (upn hconn hge1 hxw hwz1 hwz2 hxz1.symm hxz2.symm hnxz1 hnxz2)
  have hwu2 : G.Adj w u₂ := by
    by_contra hnwu2
    have hwu2_ne : u₂ ≠ w := fun h => hnu1w (h ▸ hu1u2)
    exact hu12 (upn hconn hge1 hxw.symm hxu1 hxu2 hwu1.symm hwu2_ne
      (fun h => hnu1w h.symm) hnwu2)
  have hu1z2_ne : u₁ ≠ z₂ := fun h => hnxz2 (h ▸ hxu1)
  have hz2w_ne : z₂ ≠ w := fun h => hnxz2 (h ▸ hxw)
  exact hu1z2_ne (upn hconn hge1 hwu2 hu1u2.symm hu2z2
    hwu1.symm hz2w_ne (fun h => hnu1w h.symm) hnwz2)

/-! ### Backward direction (`←`): `K_n` minus a matching is diameter-2 Bonnet–Myers sharp -/

private lemma HE (G : SimpleGraph (Fin n)) {x y : Fin n} {k : ℝ}
    (h : ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1,
      (1 - T G (L G x p) (L G y p)) / (1 - p) = k) :
    EC G x y k := by
  unfold EC
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ico (0 : ℝ) 1 ∩ Set.Ioi (1 / 2 : ℝ) ∈ 𝓝[Set.Ico (0 : ℝ) 1] 1 :=
    inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hmem] with p hp
  exact (h p ⟨le_of_lt hp.2, hp.1.2⟩).symm

private lemma cnf (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Fin n} (hfull : ∀ w, w ≠ x → G.Adj x w) :
    (U.filter (G.Adj x)).card = n - 1 := by
  have hset : U.filter (G.Adj x) = U.erase x := by
    ext w
    simp only [mf, MU, true_and, me, and_true]
    exact ⟨fun h => (G.ne_of_adj h).symm, hfull w⟩
  rw [hset, CE (MU x), CF]

private lemma cnm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmatch : ∀ a b c, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    {x xbar : Fin n} (hne : xbar ≠ x) (hnadj : ¬ G.Adj x xbar) :
    (U.filter (G.Adj x)).card = n - 2 := by
  have hset : U.filter (G.Adj x) = (U.erase x).erase xbar := by
    ext w
    simp only [mf, MU, true_and, me, and_true]
    constructor
    · intro hxw
      exact ⟨fun h => hnadj (h ▸ hxw), (G.ne_of_adj hxw).symm⟩
    · rintro ⟨hwxbar, hwx⟩
      by_contra hnxw
      exact hwxbar (hmatch x w xbar hwx.symm hne.symm hnxw hnadj)
  rw [hset, CE (me.mpr ⟨hne, MU xbar⟩),
    CE (MU x), CF]
  omega

private lemma curv_full_full (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hn : 3 ≤ n) {x y : Fin n} (hxy : G.Adj x y)
    (hx : ∀ w, w ≠ x → G.Adj x w) (hy : ∀ w, w ≠ y → G.Adj y w) :
    EC G x y ((n : ℝ) / ((n : ℝ) - 1)) := by
  classical
  have hdx : ((U.filter (G.Adj x)).card : ℝ) = (n : ℝ) - 1 := by
    rw [cnf G hx, Nat.cast_sub (by omega), Nat.cast_one]
  have hdy : ((U.filter (G.Adj y)).card : ℝ) = (n : ℝ) - 1 := by
    rw [cnf G hy, Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne_xy : x ≠ y := G.ne_of_adj hxy
  refine HE G fun p hp => ?_
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p < 1 := hp.2
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  set q : ℝ := (1 - p) / ((n : ℝ) - 1)
  have hq_nn : 0 ≤ q := div_nonneg h1mp.le hn1_pos.le
  have hpq_nn : 0 ≤ p - q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have : 1 - p ≤ p * ((n : ℝ) - 1) := by nlinarith [hp.1]
    have : q ≤ p := (div_le_iff₀ hn1_pos).mpr this
    linarith
  have hW_ge : p - q ≤ T G (L G x p) (L G y p) := by
    let φ : Fin n → ℝ := fun z => if z = x then 1 else 0
    have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · dsimp only [φ]; split_ifs <;> linarith [D hconn hab]
    have hlb := Tlip G
      (Ln G x hp0 hp1.le) (Ln G y hp0 hp1.le)
      (SL G hxy p) (SL G hxy.symm p) φ hlip
    have hval : (∑ a, φ a * (L G x p a - L G y p a)) = p - q := by
      rw [← AE _ _ (MU x)]
      have hrest :
          (∑ a ∈ U.erase x, φ a * (L G x p a - L G y p a)) = 0 := by
        refine SZ fun a ha => ?_
        have hax : a ≠ x := (me.mp ha).1
        simp [φ, hax]
      rw [hrest, add_zero]
      simp only [φ, ↓reduceIte, one_mul, Ls, La G hxy.symm, hdy, q]
    rwa [hval] at hlb
  have hW_le : T G (L G x p) (L G y p) ≤ p - q := by
    let π : Fin n → Fin n → ℝ := fun a b =>
      if a = x ∧ b = y then p - q else if a = b then q else 0
    have hnn : ∀ a b, 0 ≤ π a b := by
      intro a b; dsimp only [π]; split_ifs <;> linarith
    have hrow : ∀ a, (∑ b, π a b) = L G x p a := by
      intro a
      by_cases hax : a = x
      · subst a
        rw [← AE _ _ (MU y),
          ← AE _ _ (me.mpr ⟨hne_xy, MU x⟩)]
        have hrest : (∑ b ∈ (U.erase y).erase x, π x b) = 0 := by
          refine SZ fun b hb => ?_
          have hbx : b ≠ x := (me.mp hb).1
          have hby : b ≠ y := (me.mp (me.mp hb).2).1
          simp [π, hby, hbx.symm]
        rw [hrest, add_zero, Ls]
        simp [π, hne_xy]
      · rw [← AE _ _ (MU a)]
        have hrest : (∑ b ∈ U.erase a, π a b) = 0 := by
          refine SZ fun b hb => ?_
          have hba : b ≠ a := (me.mp hb).1
          simp [π, hax, hba.symm]
        rw [hrest, add_zero, La G (hx a hax), hdx]
        simp [π, hax, q]
    have hcol : ∀ b, (∑ a, π a b) = L G y p b := by
      intro b
      by_cases hby : b = y
      · subst b
        rw [← AE _ _ (MU x),
          ← AE _ _ (me.mpr ⟨hne_xy.symm, MU y⟩)]
        have hrest : (∑ a ∈ (U.erase x).erase y, π a y) = 0 := by
          refine SZ fun a ha => ?_
          have hay : a ≠ y := (me.mp ha).1
          have hax : a ≠ x := (me.mp (me.mp ha).2).1
          simp [π, hax, hay]
        rw [hrest, add_zero, Ls]
        simp [π, hne_xy.symm]
      · rw [← AE _ _ (MU b)]
        have hrest : (∑ a ∈ U.erase b, π a b) = 0 := by
          refine SZ fun a ha => ?_
          have hab : a ≠ b := (me.mp ha).1
          simp [π, hby, hab]
        rw [hrest, add_zero, La G (hy b hby), hdy]
        simp [π, hby, q]
    have hcost : (∑ a, ∑ b, (G.dist a b : ℝ) * π a b) = p - q := by
      rw [← AE _ _ (MU x)]
      have hrestA : (∑ a ∈ U.erase x, ∑ b, (G.dist a b : ℝ) * π a b) = 0 := by
        refine SZ fun a ha => SZ fun b _ => ?_
        have hax : a ≠ x := (me.mp ha).1
        by_cases hab : a = b
        · subst hab; simp
        · simp [π, hax, hab]
      rw [hrestA, add_zero, ← AE _ _ (MU y)]
      have hrestB : (∑ b ∈ U.erase y, (G.dist x b : ℝ) * π x b) = 0 := by
        refine SZ fun b hb => ?_
        have hby : b ≠ y := (me.mp hb).1
        by_cases hxb : x = b
        · subst hxb; simp
        · simp [π, hby, hxb]
      rw [hrestB, add_zero]
      have hdxy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
      simp [π, hdxy]
    exact (Tle G hnn hrow hcol).trans_eq hcost
  have hW : T G (L G x p) (L G y p) = p - q :=
    le_antisymm hW_le hW_ge
  rw [hW]
  have h1mp_ne : (1 - p : ℝ) ≠ 0 := h1mp.ne'
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := hn1_pos.ne'
  simp only [q]
  field_simp [h1mp_ne, hn1_ne]
  ring

private lemma curv_matched_full (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hdiam : G.diam = 2)
    (hmatch : ∀ a b c, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    (hn : 3 ≤ n) {x xbar y : Fin n}
    (hxy : G.Adj x y) (hxbar_ne : xbar ≠ x) (hnxxbar : ¬ G.Adj x xbar)
    (hy : ∀ w, w ≠ y → G.Adj y w) :
    EC G x y 1 := by
  classical
  have hdx : ((U.filter (G.Adj x)).card : ℝ) = (n : ℝ) - 2 := by
    rw [cnm G hmatch hxbar_ne hnxxbar, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hdy : ((U.filter (G.Adj y)).card : ℝ) = (n : ℝ) - 1 := by
    rw [cnf G hy, Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne_xy : x ≠ y := G.ne_of_adj hxy
  have hxbar_y : xbar ≠ y := fun h => hnxxbar (h ▸ hxy)
  have hx_adj_other : ∀ w, w ≠ x → w ≠ xbar → G.Adj x w := by
    intro w hwx hwxbar
    by_contra h
    exact hwxbar (hmatch x w xbar hwx.symm hxbar_ne.symm h hnxxbar)
  have hxbar_adj_other : ∀ w, w ≠ xbar → w ≠ x → G.Adj w xbar := by
    intro w hwxbar hwx
    by_contra h
    exact hwx (hmatch xbar w x hwxbar.symm hxbar_ne (fun h' => h h'.symm) (fun h' => hnxxbar h'.symm))
  have hediam_ne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hd_xxbar : G.dist x xbar = 2 := by
    have hle : G.dist x xbar ≤ 2 := hdiam ▸ G.dist_le_diam hediam_ne
    have hgt : 1 < G.dist x xbar := hconn.one_lt_dist_of_ne_of_not_adj hxbar_ne.symm hnxxbar
    omega
  refine HE G fun p hp => ?_
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p < 1 := hp.2
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  set q₁ : ℝ := (1 - p) / ((n : ℝ) - 1)
  set q₂ : ℝ := (1 - p) / ((n : ℝ) - 2)
  set δ : ℝ := q₂ - q₁
  have hq1_nn : 0 ≤ q₁ := div_nonneg h1mp.le hn1_pos.le
  have hq2_nn : 0 ≤ q₂ := div_nonneg h1mp.le hn2_pos.le
  have hδ_eq : δ = (1 - p) / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
    simp only [δ, q₁, q₂]
    field_simp [hn1_pos.ne', hn2_pos.ne']
    ring
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_eq]; exact div_nonneg h1mp.le (mul_nonneg hn2_pos.le hn1_pos.le)
  have hpq2_nn : 0 ≤ p - q₂ := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have : 1 - p ≤ p * ((n : ℝ) - 2) := by nlinarith [hp.1]
    have : q₂ ≤ p := (div_le_iff₀ hn2_pos).mpr this
    linarith
  have hW_ge : p ≤ T G (L G x p) (L G y p) := by
    let φ : Fin n → ℝ := fun z => if z = x then 1 else if z = xbar then -1 else 0
    have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · dsimp only [φ]
        split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
        · linarith [D hconn hab]
        · subst ha1; subst hb2; rw [hd_xxbar]; norm_num
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
    have hlb := Tlip G
      (Ln G x hp0 hp1.le) (Ln G y hp0 hp1.le)
      (SL G hxy p) (SL G hxy.symm p) φ hlip
    have hval : (∑ a, φ a * (L G x p a - L G y p a)) = p := by
      rw [← AE _ _ (MU x),
        ← AE _ _ (me.mpr ⟨hxbar_ne, MU xbar⟩)]
      have hrest : (∑ a ∈ (U.erase x).erase xbar,
          φ a * (L G x p a - L G y p a)) = 0 := by
        refine SZ fun a ha => ?_
        have haxbar : a ≠ xbar := (me.mp ha).1
        have hax : a ≠ x := (me.mp (me.mp ha).2).1
        simp [φ, hax, haxbar]
      rw [hrest, add_zero]
      simp only [φ, ↓reduceIte, hxbar_ne, one_mul, neg_one_mul, Ls,
        La G hxy.symm, Lo G hxbar_ne hnxxbar,
        La G (hy xbar hxbar_y), hdy]
      ring
    rwa [hval] at hlb
  have hW_le : T G (L G x p) (L G y p) ≤ p := by
    let π : Fin n → Fin n → ℝ := fun a b =>
      if a = x ∧ b = y then p - q₂
      else if a = x ∧ b = xbar then δ
      else if a ≠ x ∧ a ≠ y ∧ a ≠ xbar ∧ b = xbar then δ
      else if a = b then
        if a = xbar then 0 else if a = y then q₂ else q₁
      else 0
    have hnn : ∀ a b, 0 ≤ π a b := by
      intro a b; dsimp only [π]; split_ifs <;> linarith
    have hrow : ∀ a, (∑ b, π a b) = L G x p a := by
      intro a
      by_cases hax : a = x
      · subst a
        rw [← AE _ _ (MU y),
          ← AE _ _ (me.mpr ⟨hxbar_y, MU xbar⟩),
          ← AE _ _ (me.mpr
            ⟨hxbar_ne.symm, me.mpr ⟨hne_xy, MU x⟩⟩)]
        have hrest : (∑ b ∈ ((U.erase y).erase xbar).erase x, π x b) = 0 := by
          refine SZ fun b hb => ?_
          have hbx : b ≠ x := (me.mp hb).1
          have hbxbar : b ≠ xbar := (me.mp (me.mp hb).2).1
          have hby : b ≠ y :=
            (me.mp (me.mp (me.mp hb).2).2).1
          simp [π, hby, hbxbar, hbx.symm]
        rw [hrest, add_zero, Ls]
        simp [π, hxbar_y, hxbar_ne.symm, hne_xy, δ]
      · by_cases hay : a = y
        · subst a
          rw [← AE _ _ (MU y)]
          have hrest : (∑ b ∈ U.erase y, π y b) = 0 := by
            refine SZ fun b hb => ?_
            have hby : b ≠ y := (me.mp hb).1
            simp [π, hne_xy.symm, hby.symm]
          rw [hrest, add_zero, La G hxy, hdx]
          simp [π, hne_xy.symm, hxbar_y.symm, q₂]
        · by_cases haxbar : a = xbar
          · subst a
            rw [Lo G hxbar_ne hnxxbar]
            refine SZ fun b _ => ?_
            simp [π, hxbar_ne]
          · rw [← AE _ _ (MU xbar),
              ← AE _ _ (me.mpr ⟨haxbar, MU a⟩)]
            have hrest : (∑ b ∈ (U.erase xbar).erase a, π a b) = 0 := by
              refine SZ fun b hb => ?_
              have hba : b ≠ a := (me.mp hb).1
              have hbxbar : b ≠ xbar := (me.mp (me.mp hb).2).1
              simp [π, hax, hbxbar, hba.symm]
            rw [hrest, add_zero, La G (hx_adj_other a hax haxbar), hdx]
            simp only [π, hax, hay, haxbar, false_and, ↓reduceIte, ne_eq, not_false_eq_true,
              and_self, and_false, δ]
            ring
    have hcol : ∀ b, (∑ a, π a b) = L G y p b := by
      intro b
      by_cases hby : b = y
      · subst b
        rw [← AE _ _ (MU x),
          ← AE _ _ (me.mpr ⟨hne_xy.symm, MU y⟩)]
        have hrest : (∑ a ∈ (U.erase x).erase y, π a y) = 0 := by
          refine SZ fun a ha => ?_
          have hay : a ≠ y := (me.mp ha).1
          have hax : a ≠ x := (me.mp (me.mp ha).2).1
          simp [π, hax, hay, hxbar_y.symm]
        rw [hrest, add_zero, Ls]
        simp [π, hne_xy.symm, hxbar_y.symm]
      · by_cases hbxbar : b = xbar
        · subst b
          rw [← AE _ _ (MU x),
            ← AE _ _ (me.mpr ⟨hne_xy.symm, MU y⟩),
            ← AE _ _ (me.mpr
              ⟨hxbar_y, me.mpr ⟨hxbar_ne, MU xbar⟩⟩)]
          have hrest : (∑ a ∈ ((U.erase x).erase y).erase xbar, π a xbar) =
              (((n : ℝ) - 3) * δ) := by
            have hconst : ∀ a ∈ ((U.erase x).erase y).erase xbar, π a xbar = δ := by
              intro a ha
              have haxbar : a ≠ xbar := (me.mp ha).1
              have hay : a ≠ y := (me.mp (me.mp ha).2).1
              have hax : a ≠ x :=
                (me.mp (me.mp (me.mp ha).2).2).1
              simp [π, hax, hay, haxbar]
            rw [SC rfl hconst, SCT, nsmul_eq_mul]
            have hcard : (((U.erase x).erase y).erase xbar).card = n - 3 := by
              rw [CE (me.mpr
                    ⟨hxbar_y, me.mpr ⟨hxbar_ne, MU xbar⟩⟩),
                CE (me.mpr ⟨hne_xy.symm, MU y⟩),
                CE (MU x), CF]
              omega
            rw [hcard, Nat.cast_sub hn, Nat.cast_ofNat]
          rw [hrest, La G (hy xbar hxbar_y), hdy]
          simp only [π, hxbar_y, hxbar_y.symm, hne_xy.symm, hxbar_ne, ↓reduceIte,
            not_true_eq_false, and_false, ne_eq, not_false_eq_true, and_true, zero_add]
          rw [hδ_eq]
          field_simp [hn1_pos.ne', hn2_pos.ne']
          ring
        · rw [← AE _ _ (MU b)]
          have hrest : (∑ a ∈ U.erase b, π a b) = 0 := by
            refine SZ fun a ha => ?_
            have hab : a ≠ b := (me.mp ha).1
            simp [π, hby, hbxbar, hab]
          rw [hrest, add_zero, La G (hy b hby), hdy]
          simp [π, hby, hbxbar, q₁]
    have hcost : (∑ a, ∑ b, (G.dist a b : ℝ) * π a b) = p := by
      rw [← AE _ _ (MU x),
        ← AE _ _ (me.mpr ⟨hne_xy.symm, MU y⟩),
        ← AE _ _ (me.mpr
          ⟨hxbar_y, me.mpr ⟨hxbar_ne, MU xbar⟩⟩)]
      have hterm_x : (∑ b, (G.dist x b : ℝ) * π x b) = (p - q₂) + 2 * δ := by
        rw [← AE _ _ (MU y),
          ← AE _ _ (me.mpr ⟨hxbar_y, MU xbar⟩)]
        have hrest : (∑ b ∈ (U.erase y).erase xbar, (G.dist x b : ℝ) * π x b) = 0 := by
          refine SZ fun b hb => ?_
          have hbxbar : b ≠ xbar := (me.mp hb).1
          have hby : b ≠ y := (me.mp (me.mp hb).2).1
          by_cases hxb : x = b
          · subst hxb; simp
          · simp [π, hby, hbxbar, hxb]
        rw [hrest, add_zero]
        have hdxy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
        simp only [π, true_and, ↓reduceIte, hxbar_y, hdxy, hd_xxbar, Nat.cast_one, Nat.cast_ofNat]
        ring
      have hterm_y : (∑ b, (G.dist y b : ℝ) * π y b) = 0 := by
        refine SZ fun b _ => ?_
        by_cases hyb : y = b
        · subst hyb; simp
        · simp [π, hne_xy.symm, hyb]
      have hterm_xbar : (∑ b, (G.dist xbar b : ℝ) * π xbar b) = 0 := by
        refine SZ fun b _ => ?_
        by_cases hb : xbar = b
        · subst hb; simp
        · simp [π, hxbar_ne, hb]
      have hterm_rest :
          (∑ a ∈ ((U.erase x).erase y).erase xbar, ∑ b, (G.dist a b : ℝ) * π a b) =
            ((n : ℝ) - 3) * δ := by
        have hinner : ∀ a ∈ ((U.erase x).erase y).erase xbar,
            (∑ b, (G.dist a b : ℝ) * π a b) = δ := by
          intro a ha
          have haxbar : a ≠ xbar := (me.mp ha).1
          have hay : a ≠ y := (me.mp (me.mp ha).2).1
          have hax : a ≠ x :=
            (me.mp (me.mp (me.mp ha).2).2).1
          rw [← AE _ _ (MU xbar)]
          have hrestB : (∑ b ∈ U.erase xbar, (G.dist a b : ℝ) * π a b) = 0 := by
            refine SZ fun b hb => ?_
            have hbxbar : b ≠ xbar := (me.mp hb).1
            by_cases hab : a = b
            · subst hab; simp
            · simp [π, hax, hbxbar, hab]
          rw [hrestB, add_zero]
          have hd_axbar : G.dist a xbar = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr (hxbar_adj_other a haxbar hax)
          simp [π, hax, hay, haxbar, hd_axbar]
        rw [SC rfl hinner, SCT, nsmul_eq_mul]
        have hcard : (((U.erase x).erase y).erase xbar).card = n - 3 := by
          rw [CE (me.mpr
                ⟨hxbar_y, me.mpr ⟨hxbar_ne, MU xbar⟩⟩),
            CE (me.mpr ⟨hne_xy.symm, MU y⟩),
            CE (MU x), CF]
          omega
        rw [hcard, Nat.cast_sub hn, Nat.cast_ofNat]
      rw [hterm_x, hterm_y, hterm_xbar, hterm_rest, zero_add, zero_add, hδ_eq]
      simp only [q₂]
      field_simp [hn1_pos.ne', hn2_pos.ne']
      ring
    exact (Tle G hnn hrow hcol).trans_eq hcost
  have hW : T G (L G x p) (L G y p) = p :=
    le_antisymm hW_le hW_ge
  rw [hW, div_self h1mp.ne']

private lemma curv_matched_matched (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hdiam : G.diam = 2)
    (hmatch : ∀ a b c, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    (hn : 3 ≤ n) {x xbar y ybar : Fin n}
    (hxy : G.Adj x y)
    (hxbar_ne : xbar ≠ x) (hnxxbar : ¬ G.Adj x xbar)
    (hybar_ne : ybar ≠ y) (hnyybar : ¬ G.Adj y ybar) :
    EC G x y 1 := by
  classical
  have hdx : ((U.filter (G.Adj x)).card : ℝ) = (n : ℝ) - 2 := by
    rw [cnm G hmatch hxbar_ne hnxxbar, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hdy : ((U.filter (G.Adj y)).card : ℝ) = (n : ℝ) - 2 := by
    rw [cnm G hmatch hybar_ne hnyybar, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne_xy : x ≠ y := G.ne_of_adj hxy
  have hxbar_y : xbar ≠ y := fun h => hnxxbar (h ▸ hxy)
  have hybar_x : ybar ≠ x := fun h => hnyybar (h ▸ hxy.symm)
  have hxbar_ybar : xbar ≠ ybar := by
    intro h
    have hnyxbar : ¬ G.Adj xbar y := fun h' => hnyybar (h ▸ h'.symm)
    have hnxxbar' : ¬ G.Adj xbar x := fun h' => hnxxbar h'.symm
    exact hne_xy (hmatch xbar x y hxbar_ne hxbar_y hnxxbar' hnyxbar)
  have hx_adj_other : ∀ w, w ≠ x → w ≠ xbar → G.Adj x w := by
    intro w hwx hwxbar
    by_contra h
    exact hwxbar (hmatch x w xbar hwx.symm hxbar_ne.symm h hnxxbar)
  have hy_adj_other : ∀ w, w ≠ y → w ≠ ybar → G.Adj y w := by
    intro w hwy hwybar
    by_contra h
    exact hwybar (hmatch y w ybar hwy.symm hybar_ne.symm h hnyybar)
  have hybar_adj_xbar : G.Adj ybar xbar := by
    by_contra h
    have hny_ybar : ¬ G.Adj ybar y := fun h' => hnyybar h'.symm
    exact hxbar_y (hmatch ybar xbar y hxbar_ybar.symm hybar_ne h hny_ybar)
  have hediam_ne : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero (by omega)
  have hd_xxbar : G.dist x xbar = 2 := by
    have hle : G.dist x xbar ≤ 2 := hdiam ▸ G.dist_le_diam hediam_ne
    have hgt : 1 < G.dist x xbar := hconn.one_lt_dist_of_ne_of_not_adj hxbar_ne.symm hnxxbar
    omega
  refine HE G fun p hp => ?_
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p < 1 := hp.2
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  set q : ℝ := (1 - p) / ((n : ℝ) - 2)
  have hq_nn : 0 ≤ q := div_nonneg h1mp.le hn2_pos.le
  have hpq_nn : 0 ≤ p - q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have : 1 - p ≤ p * ((n : ℝ) - 2) := by nlinarith [hp.1]
    have : q ≤ p := (div_le_iff₀ hn2_pos).mpr this
    linarith
  have hW_ge : p ≤ T G (L G x p) (L G y p) := by
    let φ : Fin n → ℝ := fun z => if z = x then 1 else if z = xbar then -1 else 0
    have hlip : ∀ a b, φ a - φ b ≤ (G.dist a b : ℝ) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · dsimp only [φ]
        split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
        · linarith [D hconn hab]
        · subst ha1; subst hb2; rw [hd_xxbar]; norm_num
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
        · linarith [D hconn hab]
    have hlb := Tlip G
      (Ln G x hp0 hp1.le) (Ln G y hp0 hp1.le)
      (SL G hxy p) (SL G hxy.symm p) φ hlip
    have hval : (∑ a, φ a * (L G x p a - L G y p a)) = p := by
      rw [← AE _ _ (MU x),
        ← AE _ _ (me.mpr ⟨hxbar_ne, MU xbar⟩)]
      have hrest : (∑ a ∈ (U.erase x).erase xbar,
          φ a * (L G x p a - L G y p a)) = 0 := by
        refine SZ fun a ha => ?_
        have haxbar : a ≠ xbar := (me.mp ha).1
        have hax : a ≠ x := (me.mp (me.mp ha).2).1
        simp [φ, hax, haxbar]
      rw [hrest, add_zero]
      simp only [φ, ↓reduceIte, hxbar_ne, one_mul, neg_one_mul, Ls,
        La G hxy.symm, Lo G hxbar_ne hnxxbar,
        La G (hy_adj_other xbar hxbar_y hxbar_ybar), hdy]
      ring
    rwa [hval] at hlb
  have hW_le : T G (L G x p) (L G y p) ≤ p := by
    let π : Fin n → Fin n → ℝ := fun a b =>
      if a = x ∧ b = y then p - q
      else if a = ybar ∧ b = xbar then q
      else if a = b then
        if a = xbar ∨ a = ybar then 0 else q
      else 0
    have hnn : ∀ a b, 0 ≤ π a b := by
      intro a b; dsimp only [π]; split_ifs <;> linarith
    have hrow : ∀ a, (∑ b, π a b) = L G x p a := by
      intro a
      by_cases hax : a = x
      · subst a
        rw [← AE _ _ (MU y),
          ← AE _ _ (me.mpr ⟨hne_xy, MU x⟩)]
        have hrest : (∑ b ∈ (U.erase y).erase x, π x b) = 0 := by
          refine SZ fun b hb => ?_
          have hbx : b ≠ x := (me.mp hb).1
          have hby : b ≠ y := (me.mp (me.mp hb).2).1
          simp [π, hby, hybar_x.symm, hbx.symm]
        rw [hrest, add_zero, Ls]
        simp [π, hne_xy, hxbar_ne.symm, hybar_x.symm]
      · by_cases haybar : a = ybar
        · subst a
          rw [← AE _ _ (MU xbar)]
          have hrest : (∑ b ∈ U.erase xbar, π ybar b) = 0 := by
            refine SZ fun b hb => ?_
            have hbxbar : b ≠ xbar := (me.mp hb).1
            by_cases h : ybar = b
            · subst b; simp [π, hybar_x, hbxbar]
            · simp [π, hybar_x, hbxbar, h]
          rw [hrest, add_zero, La G (hx_adj_other ybar hybar_x hxbar_ybar.symm), hdx]
          simp [π, hybar_x, q]
        · by_cases haxbar : a = xbar
          · subst a
            rw [Lo G hxbar_ne hnxxbar]
            refine SZ fun b _ => ?_
            simp [π, hxbar_ne, hxbar_ybar]
          · rw [← AE _ _ (MU a)]
            have hrest : (∑ b ∈ U.erase a, π a b) = 0 := by
              refine SZ fun b hb => ?_
              have hba : b ≠ a := (me.mp hb).1
              simp [π, hax, haybar, hba.symm]
            rw [hrest, add_zero, La G (hx_adj_other a hax haxbar), hdx]
            simp [π, hax, haybar, haxbar, q]
    have hcol : ∀ b, (∑ a, π a b) = L G y p b := by
      intro b
      by_cases hby : b = y
      · subst b
        rw [← AE _ _ (MU x),
          ← AE _ _ (me.mpr ⟨hne_xy.symm, MU y⟩)]
        have hrest : (∑ a ∈ (U.erase x).erase y, π a y) = 0 := by
          refine SZ fun a ha => ?_
          have hay : a ≠ y := (me.mp ha).1
          have hax : a ≠ x := (me.mp (me.mp ha).2).1
          simp [π, hax, hay, hxbar_y.symm]
        rw [hrest, add_zero, Ls]
        simp [π, hne_xy.symm, hxbar_y.symm, hybar_ne.symm]
      · by_cases hbxbar : b = xbar
        · subst b
          rw [← AE _ _ (MU ybar)]
          have hrest : (∑ a ∈ U.erase ybar, π a xbar) = 0 := by
            refine SZ fun a ha => ?_
            have haybar : a ≠ ybar := (me.mp ha).1
            by_cases h : a = xbar
            · subst a; simp [π, hxbar_y, haybar]
            · simp [π, hxbar_y, haybar, h]
          rw [hrest, add_zero, La G (hy_adj_other xbar hxbar_y hxbar_ybar), hdy]
          simp [π, hybar_x, q]
        · by_cases hbybar : b = ybar
          · subst b
            rw [Lo G hybar_ne hnyybar]
            refine SZ fun a _ => ?_
            simp only [π, hybar_ne, hxbar_ybar.symm, and_false, ↓reduceIte]
            split_ifs <;> tauto
          · rw [← AE _ _ (MU b)]
            have hrest : (∑ a ∈ U.erase b, π a b) = 0 := by
              refine SZ fun a ha => ?_
              have hab : a ≠ b := (me.mp ha).1
              simp [π, hby, hbxbar, hab]
            rw [hrest, add_zero, La G (hy_adj_other b hby hbybar), hdy]
            simp [π, hby, hbxbar, hbybar, q]
    have hcost : (∑ a, ∑ b, (G.dist a b : ℝ) * π a b) = p := by
      rw [← AE _ _ (MU x),
        ← AE _ _ (me.mpr ⟨hybar_x, MU ybar⟩)]
      have hterm_x : (∑ b, (G.dist x b : ℝ) * π x b) = p - q := by
        rw [← AE _ _ (MU y)]
        have hrest : (∑ b ∈ U.erase y, (G.dist x b : ℝ) * π x b) = 0 := by
          refine SZ fun b hb => ?_
          have hby : b ≠ y := (me.mp hb).1
          by_cases h : x = b
          · subst h; simp
          · simp [π, hby, hybar_x.symm, h]
        rw [hrest, add_zero]
        have hdxy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
        simp [π, hdxy]
      have hterm_ybar : (∑ b, (G.dist ybar b : ℝ) * π ybar b) = q := by
        rw [← AE _ _ (MU xbar)]
        have hrest : (∑ b ∈ U.erase xbar, (G.dist ybar b : ℝ) * π ybar b) = 0 := by
          refine SZ fun b hb => ?_
          have hbxbar : b ≠ xbar := (me.mp hb).1
          by_cases h : ybar = b
          · subst h; simp
          · simp [π, hybar_x, hbxbar, h]
        rw [hrest, add_zero]
        have hdybar : G.dist ybar xbar = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hybar_adj_xbar
        simp [π, hybar_x, hdybar]
      have hterm_rest :
          (∑ a ∈ (U.erase x).erase ybar, ∑ b, (G.dist a b : ℝ) * π a b) = 0 := by
        refine SZ fun a ha => SZ fun b _ => ?_
        have haybar : a ≠ ybar := (me.mp ha).1
        have hax : a ≠ x := (me.mp (me.mp ha).2).1
        by_cases hab : a = b
        · subst hab; simp
        · simp [π, hax, haybar, hab]
      rw [hterm_x, hterm_ybar, hterm_rest, add_zero]
      ring
    exact (Tle G hnn hrow hcol).trans_eq hcost
  have hW : T G (L G x p) (L G y p) = p :=
    le_antisymm hW_le hW_ge
  rw [hW, div_self h1mp.ne']

private lemma backward_dir (G : SimpleGraph (Fin n)) (hconn : G.Connected) (hdiam : G.diam = 2)
    (hmatch : ∀ x y z, x ≠ y → x ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → y = z) :
    BM G := by
  have : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨a₀, b₀, hab₀⟩ := G.exists_dist_eq_diam
  rw [hdiam] at hab₀
  obtain ⟨c₀, ha₀c₀, hc₀b₀⟩ := emd hconn hab₀
  have ha₀b₀_ne : a₀ ≠ b₀ := by
    intro h; subst h; simp at hab₀
  have hna₀b₀ : ¬ G.Adj a₀ b₀ := by
    intro h; have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
  have ha₀c₀_ne : a₀ ≠ c₀ := G.ne_of_adj ha₀c₀
  have hc₀b₀_ne : c₀ ≠ b₀ := G.ne_of_adj hc₀b₀
  have hn3 : 3 ≤ n := by
    have hcard : ({a₀, b₀, c₀} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hc₀b₀_ne.symm]
      · simp [ha₀b₀_ne, ha₀c₀_ne]
    calc
      3 = ({a₀, b₀, c₀} : Finset (Fin n)).card := hcard.symm
      _ ≤ U.card := Finset.card_le_univ _
      _ = n := CF n
  have hedges : ∀ x y, G.Adj x y → ∃ k : ℝ, 1 ≤ k ∧ EC G x y k := by
    intro x y hxy
    by_cases hx : ∃ xbar, xbar ≠ x ∧ ¬ G.Adj x xbar
    · obtain ⟨xbar, hxbar_ne, hnxxbar⟩ := hx
      by_cases hy : ∃ ybar, ybar ≠ y ∧ ¬ G.Adj y ybar
      · obtain ⟨ybar, hybar_ne, hnyybar⟩ := hy
        exact ⟨1, le_rfl, curv_matched_matched G hconn hdiam hmatch hn3 hxy
          hxbar_ne hnxxbar hybar_ne hnyybar⟩
      · push Not at hy
        exact ⟨1, le_rfl, curv_matched_full G hconn hdiam hmatch hn3 hxy
          hxbar_ne hnxxbar hy⟩
    · push Not at hx
      by_cases hy : ∃ ybar, ybar ≠ y ∧ ¬ G.Adj y ybar
      · obtain ⟨ybar, hybar_ne, hnyybar⟩ := hy
        exact ⟨1, le_rfl, HES G
          (curv_matched_full G hconn hdiam hmatch hn3 hxy.symm hybar_ne hnyybar hx)⟩
      · push Not at hy
        refine ⟨(n : ℝ) / ((n : ℝ) - 1), ?_, curv_full_full G hconn hn3 hxy hx hy⟩
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        rw [one_le_div hn1_pos]
        linarith
  refine ⟨hedges, a₀, c₀, ha₀c₀, ?_⟩
  by_cases hc : ∃ cbar, cbar ≠ c₀ ∧ ¬ G.Adj c₀ cbar
  · obtain ⟨cbar, hcbar_ne, hnc₀cbar⟩ := hc
    exact curv_matched_matched G hconn hdiam hmatch hn3 ha₀c₀
      ha₀b₀_ne.symm hna₀b₀ hcbar_ne hnc₀cbar
  · push Not at hc
    exact curv_matched_full G hconn hdiam hmatch hn3 ha₀c₀
      ha₀b₀_ne.symm hna₀b₀ hc

end Helpers

end OMA.P_arxiv_2405_04703

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04703.main := by
  intro n G hconn hdiam
  exact ⟨OMA.P_arxiv_2405_04703.forward_dir G hconn hdiam,
    OMA.P_arxiv_2405_04703.backward_dir G hconn hdiam⟩
