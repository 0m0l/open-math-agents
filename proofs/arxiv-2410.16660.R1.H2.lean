import OMAReductions.R_arxiv_2410_16660_R1
import Mathlib

private lemma mod_nsmul_eq {M : Type*} [AddCommGroup M] {q : ℕ}
    (hqM : ∀ m : M, (q : ℤ) • m = 0) (k : ℕ) (m : M) : (k % q) • m = k • m := by
  have hqm : ∀ x : M, q • x = 0 := fun x => by
    simpa [natCast_zsmul] using hqM x
  conv_rhs => rw [← Nat.div_add_mod k q]
  rw [add_nsmul, mul_nsmul, hqm, nsmul_zero, zero_add]

private lemma card_filter_zero_mul_card {K M : Type*} [Field K] [Fintype K]
    [AddCommGroup M] [Module K M] [Fintype M] [DecidableEq K]
    (f : M →ₗ[K] K) (hf : ∃ w : M, f w ≠ 0) :
    (Finset.univ.filter (fun u : M => f u = 0)).card * Fintype.card K = Fintype.card M := by
  obtain ⟨w₀, hw₀⟩ := hf
  let w : M := (f w₀)⁻¹ • w₀
  have hw : f w = 1 := by simp [w, hw₀]
  let e : M ≃ {u : M // f u = 0} × K :=
    { toFun := fun u => (⟨u - f u • w, by simp [hw]⟩, f u)
      invFun := fun p => p.1.1 + p.2 • w
      left_inv := fun u => by simp
      right_inv := fun ⟨⟨u, hu⟩, c⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          simp [hu, hw]
        · simp [hu, hw] }
  rw [← Fintype.card_subtype, ← Fintype.card_prod, Fintype.card_congr e.symm]

private lemma exists_smul_eq_of_ker_le {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (f g : M →ₗ[K] K)
    (h : LinearMap.ker g ≤ LinearMap.ker f) : ∃ c : K, f = c • g := by
  by_cases hg : ∃ w : M, g w ≠ 0
  · obtain ⟨w₀, hw₀⟩ := hg
    let w : M := (g w₀)⁻¹ • w₀
    have hw : g w = 1 := by simp [w, hw₀]
    refine ⟨f w, ?_⟩
    ext u
    have hmem : u - g u • w ∈ LinearMap.ker g := by simp [LinearMap.mem_ker, hw]
    have hf0 : f (u - g u • w) = 0 := LinearMap.mem_ker.mp (h hmem)
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hf0
    simp [LinearMap.smul_apply, smul_eq_mul, hf0, mul_comm]
  · push Not at hg
    refine ⟨0, ?_⟩
    ext u
    have hmem : u ∈ LinearMap.ker g := LinearMap.mem_ker.mpr (hg u)
    simp [LinearMap.mem_ker.mp (h hmem)]

private lemma exists_good_dual {q r : ℕ} [Fact q.Prime]
    {α β : Type*} (B' : Finset α) (G : Finset β)
    (bvec : α → (Fin r → ZMod q)) (gvec : β → (Fin r → ZMod q))
    (hq : 2 * B'.card < q)
    (hb0 : ∀ x ∈ B', bvec x ≠ 0)
    (hbg : ∀ x ∈ B', ∀ g ∈ G, ∀ c : ZMod q, bvec x ≠ c • gvec g) :
    ∃ u : Fin r → ZMod q,
      (∀ x ∈ B', dotProduct u (bvec x) ≠ 0) ∧
      G.card ≤ 2 * q * (G.filter (fun g => dotProduct u (gvec g) = 0)).card := by
  classical
  let V := Fin r → ZMod q
  let N : ℕ := Fintype.card V
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hN_pos : 0 < N := Fintype.card_pos
  let ev (v : V) : V →ₗ[ZMod q] ZMod q :=
    { toFun := fun u => dotProduct u v
      map_add' := fun u₁ u₂ => add_dotProduct u₁ u₂ v
      map_smul' := fun c u => smul_dotProduct c u v }
  have hev_ne : ∀ v : V, v ≠ 0 → ∃ u : V, ev v u ≠ 0 := by
    intro v hv
    have ⟨i, hi⟩ : ∃ i : Fin r, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    refine ⟨Pi.single i 1, ?_⟩
    simp [ev, dotProduct, Pi.single_apply, hi]
  have hcard_ev : ∀ v : V, v ≠ 0 →
      (Finset.univ.filter (fun u : V => dotProduct u v = 0)).card * q = N := by
    intro v hv
    have h1 := card_filter_zero_mul_card (ev v) (hev_ne v hv)
    simpa [ev, ZMod.card, N] using h1
  let Good : Finset V := Finset.univ.filter (fun u : V => ∀ x ∈ B', dotProduct u (bvec x) ≠ 0)
  have hGood_compl : (Finset.univ \ Good).card * q ≤ B'.card * N := by
    have hsub : Finset.univ \ Good ⊆
        B'.biUnion (fun x => Finset.univ.filter (fun u : V => dotProduct u (bvec x) = 0)) := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Good, Finset.mem_filter,
        not_forall, not_not] at hu
      obtain ⟨x, hx, hux⟩ := hu
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux⟩⟩
    calc (Finset.univ \ Good).card * q
        ≤ (B'.biUnion (fun x => Finset.univ.filter (fun u : V => dotProduct u (bvec x) = 0))).card * q :=
          Nat.mul_le_mul_right q (Finset.card_le_card hsub)
      _ ≤ (∑ x ∈ B', (Finset.univ.filter (fun u : V => dotProduct u (bvec x) = 0)).card) * q :=
          Nat.mul_le_mul_right q Finset.card_biUnion_le
      _ = ∑ x ∈ B', (Finset.univ.filter (fun u : V => dotProduct u (bvec x) = 0)).card * q :=
          Finset.sum_mul _ _ _
      _ = ∑ _x ∈ B', N := Finset.sum_congr rfl fun x hx => hcard_ev (bvec x) (hb0 x hx)
      _ = B'.card * N := by simp
  have hGood_sum : Good.card + (Finset.univ \ Good).card = N := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
    simpa [N, add_comm] using this
  have hGood_lb : N < 2 * Good.card := by
    have h1 : N * q ≤ Good.card * q + B'.card * N := by
      have : (Good.card + (Finset.univ \ Good).card) * q = N * q := by rw [hGood_sum]
      rw [add_mul] at this
      omega
    have h2 : 2 * B'.card * N < q * N := Nat.mul_lt_mul_of_pos_right hq hN_pos
    have h3 : N * q < 2 * Good.card * q := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have hGood_ne : Good.Nonempty := Finset.card_pos.mp (by omega)
  have hGood_g : ∀ g ∈ G,
      N ≤ 2 * q * (Good.filter (fun u : V => dotProduct u (gvec g) = 0)).card := by
    intro g hg
    by_cases hg0 : gvec g = 0
    · have hfilt : Good.filter (fun u : V => dotProduct u (gvec g) = 0) = Good := by
        ext u
        simp [hg0]
      rw [hfilt]
      have h1 : N ≤ 2 * Good.card := hGood_lb.le
      nlinarith
    · let Hg : Finset V := Finset.univ.filter (fun u : V => dotProduct u (gvec g) = 0)
      let Goodg : Finset V := Good.filter (fun u : V => dotProduct u (gvec g) = 0)
      have hHg_card : Hg.card * q = N := hcard_ev (gvec g) hg0
      have hGoodg_sub : Goodg ⊆ Hg := by
        intro u hu
        simp only [Goodg, Hg, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      have hpair : ∀ x ∈ B', (Hg.filter (fun u : V => dotProduct u (bvec x) = 0)).card * (q * q) = N := by
        intro x hx
        let fx : LinearMap.ker (ev (gvec g)) →ₗ[ZMod q] ZMod q :=
          (ev (bvec x)).comp (LinearMap.ker (ev (gvec g))).subtype
        have hfx_ne : ∃ w : LinearMap.ker (ev (gvec g)), fx w ≠ 0 := by
          by_contra h
          push Not at h
          have hker : LinearMap.ker (ev (gvec g)) ≤ LinearMap.ker (ev (bvec x)) := by
            intro u hu
            exact LinearMap.mem_ker.mpr (h ⟨u, hu⟩)
          obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (ev (bvec x)) (ev (gvec g)) hker
          apply hbg x hx g hg c
          ext i
          have hci := congrArg (fun φ : V →ₗ[ZMod q] ZMod q => φ (Pi.single i 1)) hc
          simpa [ev, dotProduct, Pi.single_apply] using hci
        have h1 := card_filter_zero_mul_card fx hfx_ne
        rw [ZMod.card] at h1
        have hHg_eq : Fintype.card (LinearMap.ker (ev (gvec g))) = Hg.card := by
          rw [Fintype.card_subtype]
          congr 1
          ext u
          simp [Hg, ev]
        have hpair_eq : (Hg.filter (fun u : V => dotProduct u (bvec x) = 0)).card =
            (Finset.univ.filter (fun w : LinearMap.ker (ev (gvec g)) => fx w = 0)).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun ⟨u, hu⟩ =>
                ⟨⟨u, by
                  simp only [Hg, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact LinearMap.mem_ker.mpr hu.1⟩, by
                  simp only [Hg, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩⟩
              invFun := fun ⟨⟨u, hug⟩, hux⟩ =>
                ⟨u, by
                  simp only [Hg, Finset.mem_filter, Finset.mem_univ, true_and] at hux ⊢
                  exact ⟨LinearMap.mem_ker.mp hug, hux⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [hpair_eq, ← mul_assoc, h1, hHg_eq, hHg_card]
      have hbad : (Hg \ Goodg).card * (q * q) ≤ B'.card * N := by
        have hsub : Hg \ Goodg ⊆
            B'.biUnion (fun x => Hg.filter (fun u : V => dotProduct u (bvec x) = 0)) := by
          intro u hu
          obtain ⟨huHg, huNot⟩ := Finset.mem_sdiff.mp hu
          have hug : dotProduct u (gvec g) = 0 := (Finset.mem_filter.mp huHg).2
          have hnot : ¬ ∀ x ∈ B', dotProduct u (bvec x) ≠ 0 := fun hall =>
            huNot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall⟩, hug⟩)
          push Not at hnot
          obtain ⟨x, hx, hux⟩ := hnot
          exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨huHg, hux⟩⟩
        calc (Hg \ Goodg).card * (q * q)
            ≤ (B'.biUnion (fun x => Hg.filter (fun u : V => dotProduct u (bvec x) = 0))).card * (q * q) :=
              Nat.mul_le_mul_right (q * q) (Finset.card_le_card hsub)
          _ ≤ (∑ x ∈ B', (Hg.filter (fun u : V => dotProduct u (bvec x) = 0)).card) * (q * q) :=
              Nat.mul_le_mul_right (q * q) Finset.card_biUnion_le
          _ = ∑ x ∈ B', (Hg.filter (fun u : V => dotProduct u (bvec x) = 0)).card * (q * q) :=
              Finset.sum_mul _ _ _
          _ = ∑ _x ∈ B', N := Finset.sum_congr rfl fun x hx => hpair x hx
          _ = B'.card * N := by simp
      have hsum : Goodg.card + (Hg \ Goodg).card = Hg.card := by
        have := Finset.card_sdiff_add_card_eq_card hGoodg_sub
        omega
      have h1 : N * q ≤ Goodg.card * (q * q) + B'.card * N := by
        have : (Goodg.card + (Hg \ Goodg).card) * (q * q) = N * q := by
          rw [hsum, ← mul_assoc, hHg_card]
        rw [add_mul] at this
        omega
      have h2 : 2 * B'.card * N ≤ q * N := Nat.mul_le_mul_right N hq.le
      have h3 : N * q ≤ (2 * q * Goodg.card) * q := by nlinarith
      exact Nat.le_of_mul_le_mul_right h3 hq_pos
  have hdouble : G.card * Good.card ≤
      ∑ u ∈ Good, 2 * q * (G.filter (fun g => dotProduct u (gvec g) = 0)).card := by
    have hGood_le : Good.card ≤ N := by
      simpa [N] using Finset.card_le_univ Good
    calc G.card * Good.card
        ≤ G.card * N := Nat.mul_le_mul_left G.card hGood_le
      _ = ∑ _g ∈ G, N := by simp
      _ ≤ ∑ g ∈ G, 2 * q * (Good.filter (fun u : V => dotProduct u (gvec g) = 0)).card :=
          Finset.sum_le_sum fun g hg => hGood_g g hg
      _ = 2 * q * ∑ g ∈ G, (Good.filter (fun u : V => dotProduct u (gvec g) = 0)).card := by
          rw [Finset.mul_sum]
      _ = 2 * q * ∑ g ∈ G, ∑ u ∈ Good, if dotProduct u (gvec g) = 0 then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = 2 * q * ∑ u ∈ Good, ∑ g ∈ G, if dotProduct u (gvec g) = 0 then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ u ∈ Good, 2 * q * (G.filter (fun g => dotProduct u (gvec g) = 0)).card := by
          rw [Finset.mul_sum]
          simp only [Finset.card_filter]
  by_contra hno
  push Not at hno
  have hlt : ∑ u ∈ Good, 2 * q * (G.filter (fun g => dotProduct u (gvec g) = 0)).card <
      ∑ _u ∈ Good, G.card := by
    apply Finset.sum_lt_sum_of_nonempty hGood_ne
    intro u hu
    exact hno u (Finset.mem_filter.mp hu).2
  have hconst : ∑ _u ∈ Good, G.card = G.card * Good.card := by
    simp [mul_comm]
  omega

theorem OMA.solution : OMA.R_arxiv_2410_16660_R1.H2 := by
  classical
  intro n L B G q _hdisc hq_prime hq_card hG_ne hBL hGL hsep
  have : Fact q.Prime := ⟨hq_prime⟩
  let qL : Submodule ℤ L := LinearMap.range ((q : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))
  let Q := L ⧸ qL
  let π : L →ₗ[ℤ] Q := Submodule.mkQ qL
  have hqQ : ∀ m : Q, (q : ℤ) • m = 0 := by
    intro m
    refine Quotient.inductionOn' m fun x => ?_
    change π ((q : ℤ) • x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  let _ : Module (ZMod q) Q :=
    { smul := fun c m => c.val • m
      one_smul := fun m => by
        have : Fact (1 < q) := ⟨hq_prime.one_lt⟩
        change (1 : ZMod q).val • m = m
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b m => by
        change (a * b).val • m = a.val • (b.val • m)
        rw [ZMod.val_mul, mod_nsmul_eq hqQ, mul_nsmul']
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add x y a.val
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, mod_nsmul_eq hqQ, add_nsmul]
      zero_smul := fun x => by
        change (0 : ZMod q).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }
  have hcast_smul : ∀ (a : ℤ) (m : Q), (a : ZMod q) • m = a • m := by
    intro a m
    cases a with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, natCast_zsmul]
      change (k : ZMod q).val • m = k • m
      rw [ZMod.val_natCast, mod_nsmul_eq hqQ]
    | negSucc k =>
      have h1 : (Int.negSucc k : ZMod q) = -((k + 1 : ℕ) : ZMod q) := by
        simp [Int.negSucc_eq]
      have h2 : Int.negSucc k • m = -((k + 1 : ℕ) • m) := by
        rw [Int.negSucc_eq, neg_zsmul, ← Int.natCast_succ, natCast_zsmul]
      rw [h1, neg_smul, h2]
      congr 1
      change ((k + 1 : ℕ) : ZMod q).val • m = (k + 1) • m
      rw [ZMod.val_natCast, mod_nsmul_eq hqQ]
  let liftL : EuclideanSpace ℝ (Fin n) → Q := fun x =>
    if hx : x ∈ L then π ⟨x, hx⟩ else 0
  have hliftL : ∀ x (hx : x ∈ L), liftL x = π ⟨x, hx⟩ := fun x hx => dif_pos hx
  let W : Submodule (ZMod q) Q := Submodule.span (ZMod q) (((B ∪ G).image liftL : Finset Q) : Set Q)
  have : Module.Finite (ZMod q) W :=
    Module.Finite.span_of_finite (ZMod q) (Finset.finite_toSet _)
  let r := Module.finrank (ZMod q) W
  let e : Module.Basis (Fin r) (ZMod q) W := Module.finBasis (ZMod q) W
  have hmemW : ∀ x ∈ B ∪ G, liftL x ∈ W := fun x hx =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftL hx))
  let toV : EuclideanSpace ℝ (Fin n) → (Fin r → ZMod q) := fun x =>
    if hx : x ∈ B ∪ G then e.equivFun ⟨liftL x, hmemW x hx⟩ else 0
  have htoV : ∀ x (hx : x ∈ B ∪ G), toV x = e.equivFun ⟨liftL x, hmemW x hx⟩ :=
    fun x hx => dif_pos hx
  let B' := B.erase 0
  have hB'_card : 2 * B'.card < q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_erase_le)) hq_card
  have hqL_mem : ∀ x : L, π x = 0 → ∃ z ∈ L, (q : ℤ) • z = (x : EuclideanSpace ℝ (Fin n)) := by
    intro x hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨z, hz⟩
    exact ⟨z.1, z.2, congrArg Subtype.val hz⟩
  have hb0 : ∀ x ∈ B', toV x ≠ 0 := by
    intro x hx hzero
    obtain ⟨hx0, hxB⟩ := Finset.mem_erase.mp hx
    obtain ⟨g, hg⟩ := hG_ne
    have hxBG : x ∈ B ∪ G := Finset.mem_union_left G hxB
    rw [htoV x hxBG] at hzero
    have hw0 : (⟨liftL x, hmemW x hxBG⟩ : W) = 0 := e.equivFun.injective (by simpa using hzero)
    have hπ0 : π ⟨x, hBL x hxB⟩ = 0 := by
      have h1 : liftL x = 0 := congrArg Subtype.val hw0
      rwa [hliftL x (hBL x hxB)] at h1
    obtain ⟨z, hzL, hz⟩ := hqL_mem ⟨x, hBL x hxB⟩ hπ0
    exact hsep x hxB hx0 g hg 0 z hzL (by simpa using hz)
  have hbg : ∀ x ∈ B', ∀ g ∈ G, ∀ c : ZMod q, toV x ≠ c • toV g := by
    intro x hx g hg c heq
    obtain ⟨hx0, hxB⟩ := Finset.mem_erase.mp hx
    have hxBG : x ∈ B ∪ G := Finset.mem_union_left G hxB
    have hgBG : g ∈ B ∪ G := Finset.mem_union_right B hg
    rw [htoV x hxBG, htoV g hgBG, ← map_smul] at heq
    have hweq : (⟨liftL x, hmemW x hxBG⟩ : W) = c • ⟨liftL g, hmemW g hgBG⟩ :=
      e.equivFun.injective heq
    have hπeq : π ⟨x, hBL x hxB⟩ = c • π ⟨g, hGL g hg⟩ := by
      have h1 : liftL x = c • liftL g := congrArg Subtype.val hweq
      simpa [hliftL x (hBL x hxB), hliftL g (hGL g hg)] using h1
    let a : ℤ := -(c.val : ℤ)
    have ha_cast : (a : ZMod q) = -c := by
      simp [a]
    have hmemL : x + a • g ∈ L := L.add_mem (hBL x hxB) (L.smul_mem a (hGL g hg))
    have hπ0 : π ⟨x + a • g, hmemL⟩ = 0 := by
      have hsub : (⟨x + a • g, hmemL⟩ : L) = ⟨x, hBL x hxB⟩ + a • ⟨g, hGL g hg⟩ := rfl
      rw [hsub, map_add, map_zsmul, ← hcast_smul a, ha_cast, hπeq, neg_smul,
        add_neg_cancel]
    obtain ⟨z, hzL, hz⟩ := hqL_mem ⟨x + a • g, hmemL⟩ hπ0
    exact hsep x hxB hx0 g hg a z hzL hz
  obtain ⟨u, hu_good, hu_card⟩ := exists_good_dual B' G toV toV hB'_card hb0 hbg
  let φW : W →ₗ[ZMod q] ZMod q :=
    { toFun := fun w => dotProduct u (e.equivFun w)
      map_add' := fun w₁ w₂ => by rw [map_add, dotProduct_add]
      map_smul' := fun c w => by simp [dotProduct_smul] }
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let ψ : Q →ₗ[ZMod q] ZMod q := φW.comp (Submodule.projectionOnto W W' hW')
  have hψW : ∀ w : W, ψ (w : Q) = dotProduct u (e.equivFun w) := by
    intro w
    change φW (Submodule.projectionOnto W W' hW' w) = _
    rw [Submodule.projectionOnto_apply_left]
    rfl
  let K : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | ∃ hx : x ∈ L, ψ (π ⟨x, hx⟩) = 0}
      zero_mem' := ⟨L.zero_mem, by
        have h0 : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
        rw [h0, map_zero, map_zero]⟩
      add_mem' := fun {x y} ⟨hxL, hψx⟩ ⟨hyL, hψy⟩ => ⟨L.add_mem hxL hyL, by
        have hadd : (⟨x + y, L.add_mem hxL hyL⟩ : L) = ⟨x, hxL⟩ + ⟨y, hyL⟩ := rfl
        rw [hadd, map_add, map_add, hψx, hψy, add_zero]⟩
      smul_mem' := fun a {x} ⟨hxL, hψx⟩ => ⟨L.smul_mem a hxL, by
        have hsmul : (⟨a • x, L.smul_mem a hxL⟩ : L) = a • ⟨x, hxL⟩ := rfl
        rw [hsmul, map_zsmul, ← hcast_smul a, map_smul, hψx, smul_zero]⟩ }
  let S : Finset (EuclideanSpace ℝ (Fin n)) := G.filter (fun g => dotProduct u (toV g) = 0)
  refine ⟨K, S, ?_, ?_, ?_, ?_, ?_, hu_card⟩
  · rintro x ⟨hxL, _⟩
    exact hxL
  · intro x hxL
    refine ⟨L.smul_mem (q : ℤ) hxL, ?_⟩
    have hsmul : (⟨(q : ℤ) • x, L.smul_mem (q : ℤ) hxL⟩ : L) = (q : ℤ) • ⟨x, hxL⟩ := rfl
    rw [hsmul, map_zsmul, hqQ, map_zero]
  · rintro x hxB ⟨hxL, hψx⟩
    by_contra hx0
    have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hx0, hxB⟩
    have hxBG : x ∈ B ∪ G := Finset.mem_union_left G hxB
    have hne := hu_good x hxB'
    rw [htoV x hxBG] at hne
    rw [← hliftL x hxL] at hψx
    have heq : ψ (liftL x) = dotProduct u (e.equivFun ⟨liftL x, hmemW x hxBG⟩) :=
      hψW ⟨liftL x, hmemW x hxBG⟩
    exact hne (heq.symm.trans hψx)
  · exact Finset.filter_subset _ G
  · intro g hgS
    obtain ⟨hgG, hdot⟩ := Finset.mem_filter.mp hgS
    have hgL : g ∈ L := hGL g hgG
    have hgBG : g ∈ B ∪ G := Finset.mem_union_right B hgG
    refine ⟨hgL, ?_⟩
    rw [htoV g hgBG] at hdot
    rw [← hliftL g hgL]
    exact (hψW ⟨liftL g, hmemW g hgBG⟩).trans hdot
