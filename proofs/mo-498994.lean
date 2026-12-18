import OMAStatements.S_mo_498994
import Mathlib

namespace MO498994

open Set Cardinal

def KP (K : Set (ℝ × ℝ)) : Prop := IsClosed K ∧ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Prod.fst '' K

lemma card_closed : #{K : Set (ℝ × ℝ) // IsClosed K} ≤ 𝔠 := by
  let B := TopologicalSpace.countableBasis (ℝ × ℝ)
  have hB := TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)
  let g : {K : Set (ℝ × ℝ) // IsClosed K} → Set B := fun K => {s | (s : Set (ℝ × ℝ)) ⊆ K.1ᶜ}
  have hg : Function.Injective g := by
    intro K L hKL
    have e1 := hB.open_eq_sUnion' K.2.isOpen_compl
    have e2 := hB.open_eq_sUnion' L.2.isOpen_compl
    have hs : {s ∈ TopologicalSpace.countableBasis (ℝ × ℝ) | s ⊆ K.1ᶜ} =
        {s ∈ TopologicalSpace.countableBasis (ℝ × ℝ) | s ⊆ L.1ᶜ} := by
      ext s
      constructor
      · rintro ⟨hs, hsK⟩
        have h1 : (⟨s, hs⟩ : B) ∈ g K := hsK
        rw [hKL] at h1
        exact ⟨hs, h1⟩
      · rintro ⟨hs, hsL⟩
        have h1 : (⟨s, hs⟩ : B) ∈ g L := hsL
        rw [← hKL] at h1
        exact ⟨hs, h1⟩
    apply Subtype.ext
    have : K.1ᶜ = L.1ᶜ := by rw [e1, e2, hs]
    exact compl_inj_iff.1 this
  calc #{K : Set (ℝ × ℝ) // IsClosed K} ≤ #(Set B) := mk_le_of_injective hg
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero
        (mk_le_aleph0_iff.2 (TopologicalSpace.countable_countableBasis (ℝ × ℝ)).to_subtype)
    _ = 𝔠 := two_power_aleph0

lemma card_KP : #{K // KP K} ≤ 𝔠 :=
  (mk_le_of_injective (f := fun K : {K // KP K} => (⟨K.1, K.2.1⟩ : {K : Set (ℝ × ℝ) // IsClosed K}))
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))).trans card_closed

lemma exists_enum : ∃ E : ℝ → {K // KP K}, Function.Surjective E := by
  have h : #{K // KP K} ≤ #ℝ := by rw [mk_real]; exact card_KP
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 h
  haveI : Nonempty {K // KP K} :=
    ⟨⟨univ, isClosed_univ, 0, 1, zero_lt_one, fun x _ => ⟨(x, 0), mem_univ _, rfl⟩⟩⟩
  exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩

theorem exists_jones : ∃ F : ℝ →ₗ[ℚ] ℝ, ∀ K : Set (ℝ × ℝ), KP K → ∃ x, (x, F x) ∈ K := by
  obtain ⟨E, hE⟩ := exists_enum
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq ℝ
  have hseg : ∀ x, #{y // r y x} < 𝔠 := by
    intro x
    have h1 := Ordinal.typein_lt_type r x
    rw [← hr] at h1
    have h2 := Cardinal.lt_ord.1 h1
    rwa [Ordinal.card_typein, mk_real] at h2
  have hspan_small : ∀ (x : ℝ) (g : {y // r y x} → ℝ),
      #(Submodule.span ℚ (range g)) < 𝔠 := by
    intro x g
    have hle : #(Submodule.span ℚ (range g)) ≤ #({y // r y x} →₀ ℚ) := by
      apply mk_le_of_surjective (f := fun v => (⟨Finsupp.linearCombination ℚ g v, by
        rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ v⟩ :
          Submodule.span ℚ (range g)))
      rintro ⟨z, hz⟩
      rw [← Finsupp.range_linearCombination] at hz
      obtain ⟨v, rfl⟩ := hz
      exact ⟨v, rfl⟩
    refine hle.trans_lt ?_
    by_cases hne : Nonempty {y // r y x}
    · rw [mk_finsupp_of_infinite', Cardinal.mkRat]
      exact max_lt (hseg x) aleph0_lt_continuum
    · haveI : IsEmpty {y // r y x} := not_nonempty_iff.1 hne
      have h1 : #({y // r y x} →₀ ℚ) ≤ 1 := Cardinal.le_one_iff_subsingleton.2 inferInstance
      exact h1.trans_lt (one_lt_aleph0.trans aleph0_lt_continuum)
  have hchoose : ∀ (i : ℝ) (g : {y // r y i} → ℝ),
      ∃ z, z ∈ Prod.fst '' (E i).1 ∧ z ∉ Submodule.span ℚ (range g) := by
    intro i g
    obtain ⟨a, b, hab, hsub⟩ := (E i).2.2
    by_contra hc; push Not at hc
    have h1 : Ioo a b ⊆ ((Submodule.span ℚ (range g) : Submodule ℚ ℝ) : Set ℝ) :=
      fun z hz => hc z (hsub hz)
    have h2 := mk_le_mk_of_subset h1
    rw [mk_Ioo_real hab] at h2
    exact absurd (h2.trans_lt (hspan_small i g)) (lt_irrefl _)
  let step : (i : ℝ) → ((j : ℝ) → r j i → ℝ) → ℝ := fun i prev =>
    Classical.choose (hchoose i (fun j => prev j.1 j.2))
  have wf : WellFounded r := IsWellFounded.wf
  let xs : ℝ → ℝ := wf.fix step
  have hxs_eq : ∀ i, xs i = step i (fun j _ => xs j) := fun i => wf.fix_eq step i
  have hxs : ∀ i, xs i ∈ Prod.fst '' (E i).1 ∧
      xs i ∉ Submodule.span ℚ (range (fun j : {y // r y i} => xs j.1)) := by
    intro i
    rw [hxs_eq i]
    exact Classical.choose_spec (hchoose i (fun j => xs j.1))
  have hli : LinearIndependent ℚ xs := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    by_contra hci
    let T := s.filter (fun j => c j ≠ 0)
    have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩
    obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T (Ordinal.typein r) hT
    have hmT' := Finset.mem_filter.1 hmT
    have hsplit : c m • xs m + ∑ j ∈ s.erase m, c j • xs j = 0 := by
      rw [Finset.add_sum_erase s (fun j => c j • xs j) hmT'.1]; exact hsum
    have hrest : ∑ j ∈ s.erase m, c j • xs j ∈
        Submodule.span ℚ (range (fun j : {y // r y m} => xs j.1)) := by
      apply Submodule.sum_mem
      intro j hj
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]; exact Submodule.zero_mem _
      · have hjT : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hj, hcj⟩
        have hjm : j ≠ m := Finset.ne_of_mem_erase hj
        have hle := hmax j hjT
        have hlt : Ordinal.typein r j < Ordinal.typein r m :=
          lt_of_le_of_ne hle (fun h => hjm (Ordinal.typein_injective r h))
        have hrjm : r j m := (Ordinal.typein_lt_typein r).1 hlt
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hrjm⟩, rfl⟩)
    have hxm : xs m = -(c m)⁻¹ • ∑ j ∈ s.erase m, c j • xs j := by
      have h1 : c m • xs m = -∑ j ∈ s.erase m, c j • xs j := eq_neg_of_add_eq_zero_left hsplit
      rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hmT'.2, one_smul]
    apply (hxs m).2
    rw [hxm]
    exact Submodule.smul_mem _ _ hrest
  have hy : ∀ i, ∃ y, (xs i, y) ∈ (E i).1 := by
    intro i
    obtain ⟨⟨p1, p2⟩, hp, hpx⟩ := (hxs i).1
    simp only at hpx
    rw [← hpx]; exact ⟨p2, hp⟩
  choose ys hys using hy
  let bs := Module.Basis.span hli
  let g0 : Submodule.span ℚ (range xs) →ₗ[ℚ] ℝ := bs.constr ℚ ys
  obtain ⟨F, hF⟩ := LinearMap.exists_extend g0
  refine ⟨F, fun K hK => ?_⟩
  obtain ⟨i, hi⟩ := hE ⟨K, hK⟩
  refine ⟨xs i, ?_⟩
  have hFi : F (xs i) = ys i := by
    have h1 : ((bs i : Submodule.span ℚ (range xs)) : ℝ) = xs i := by rw [Module.Basis.span_apply]
    have h2 := congrArg (fun φ => φ (bs i)) hF
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
    rw [h1] at h2; rw [h2]; exact bs.constr_basis ℚ ys i
  rw [hFi]
  have := hys i
  rw [hi] at this
  exact this

end MO498994

namespace MO498994

open Set Metric

def GS (F : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 = F p.1}

lemma dense_graph (F : ℝ → ℝ) (hJ : ∀ K, KP K → ∃ x, (x, F x) ∈ K) (p : ℝ × ℝ) (ε : ℝ)
    (hε : 0 < ε) : ∃ x, dist (x, F x) p < ε := by
  have hK : KP (closedBall p (ε/2)) := by
    refine ⟨isClosed_closedBall, p.1 - ε/2, p.1 + ε/2, by linarith, fun t ht => ⟨(t, p.2), ?_, rfl⟩⟩
    rw [mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq]
    apply max_le _ (by linarith)
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨x, hx⟩ := hJ _ hK
  exact ⟨x, lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith)⟩

lemma not_lc (F : ℝ → ℝ) (hF0 : F 0 = 0) (hJ : ∀ K, KP K → ∃ x, (x, F x) ∈ K) :
    ¬ LocallyCompactSpace (GS F) := by
  intro hlc
  have h0 : ((0:ℝ), (0:ℝ)) ∈ GS F := by simp [GS, hF0]
  obtain ⟨N, hNc, hNn⟩ := exists_compact_mem_nhds (⟨((0:ℝ), (0:ℝ)), h0⟩ : GS F)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hNn
  have hN'c : IsClosed (Subtype.val '' N) := (hNc.image continuous_subtype_val).isClosed
  have hmem : ((0:ℝ), δ/2) ∈ Subtype.val '' N := by
    rw [← hN'c.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx⟩ := dense_graph F hJ ((0:ℝ), δ/2) (min ε (δ/2)) (lt_min hε (by linarith))
    have hxS : (x, F x) ∈ GS F := rfl
    refine ⟨(x, F x), ⟨⟨(x, F x), hxS⟩, hball ?_, rfl⟩, ?_⟩
    · rw [mem_ball, Subtype.dist_eq]
      have h2 : dist ((0:ℝ), δ/2) ((0:ℝ), (0:ℝ)) = δ/2 := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]; simp [abs_of_pos hδ]; linarith
      have h3 := dist_triangle (x, F x) ((0:ℝ), δ/2) ((0:ℝ), (0:ℝ))
      have h4 : dist (x, F x) ((0:ℝ), δ/2) < δ/2 := lt_of_lt_of_le hx (min_le_right _ _)
      show dist (x, F x) ((0:ℝ), (0:ℝ)) < δ
      linarith
    · rw [dist_comm]; exact lt_of_lt_of_le hx (min_le_left _ _)
  obtain ⟨q, _, hq⟩ := hmem
  have hq2 := q.2
  rw [hq] at hq2
  simp only [GS, mem_setOf_eq, hF0] at hq2
  linarith

lemma sweep (F : ℝ → ℝ) (P Q : Set (ℝ × ℝ)) (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hcov : ∀ x, (x, F x) ∈ P ∪ Q)
    (hW : ∀ c d : ℝ, c < d → ∃ x ∈ Ioo c d, ∀ y, (x, y) ∈ P ∪ Q)
    (hl : ∀ x, (∀ y, (x, y) ∈ P ∪ Q) → (∀ y, (x, y) ∈ P) ∨ (∀ y, (x, y) ∈ Q))
    (c d : ℝ) (hcd : c < d) (hc : ∀ y, (c, y) ∈ P) (hd : ∀ y, (d, y) ∈ Q) : False := by
  let T := {x | x ∈ Icc c d ∧ ∀ x' ∈ Icc c x, (∀ y, (x', y) ∈ P ∪ Q) → ∀ y, (x', y) ∈ P}
  have hcT : c ∈ T := ⟨⟨le_rfl, hcd.le⟩, fun x' hx' _ y => by
    have : x' = c := le_antisymm hx'.2 hx'.1
    rw [this]; exact hc y⟩
  have hbdd : BddAbove T := ⟨d, fun x hx => hx.1.2⟩
  have hTne : T.Nonempty := ⟨c, hcT⟩
  have hcs : c ≤ sSup T := le_csSup hbdd hcT
  have hsd : sSup T ≤ d := csSup_le hTne (fun x hx => hx.1.2)
  have below : ∀ x', c ≤ x' → x' < sSup T → (∀ y, (x', y) ∈ P ∪ Q) → ∀ y, (x', y) ∈ P := by
    intro x' h1 h2 hf
    obtain ⟨t, htT, hxt⟩ := exists_lt_of_lt_csSup hTne h2
    exact htT.2 x' ⟨h1, hxt.le⟩ hf
  rcases hcov (sSup T) with hsP | hsQ
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hP _ hsP
    have near : ∀ x', |x' - sSup T| < δ → (∀ y, (x', y) ∈ P ∪ Q) → ∀ y, (x', y) ∈ P := by
      intro x' hx' hf
      have hin : (x', F (sSup T)) ∈ P := hball (by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]; exact max_lt hx' hδ)
      rcases hl x' hf with h | h
      · exact h
      · exact absurd (h (F (sSup T))) (Set.disjoint_left.1 hPQ hin)
    rcases eq_or_lt_of_le hsd with hseq | hslt
    · rw [hseq] at hsP; exact Set.disjoint_left.1 hPQ hsP (hd _)
    · have hs'T : min (sSup T + δ/2) d ∈ T := by
        refine ⟨⟨le_min (by linarith) hcd.le, min_le_right _ _⟩, fun x' hx' hf => ?_⟩
        by_cases hxs : x' < sSup T
        · exact below x' hx'.1 hxs hf
        · push Not at hxs
          apply near x' _ hf
          have := min_le_left (sSup T + δ/2) d
          rw [abs_lt]; constructor <;> linarith [hx'.2]
      have h1 := le_csSup hbdd hs'T
      have h2 : sSup T < min (sSup T + δ/2) d := lt_min (by linarith) hslt
      linarith
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hQ _ hsQ
    rcases eq_or_lt_of_le hcs with hceq | hclt
    · rw [← hceq] at hsQ; exact Set.disjoint_left.1 hPQ (hc _) hsQ
    · obtain ⟨x', hx', hf⟩ := hW (max c (sSup T - δ)) (sSup T) (max_lt hclt (by linarith))
      have hP' := below x' (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx'.1)) hx'.2 hf (F (sSup T))
      have hQ' : (x', F (sSup T)) ∈ Q := hball (by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]
        apply max_lt _ hδ
        have := le_max_right c (sSup T - δ)
        rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2])
      exact Set.disjoint_left.1 hPQ hP' hQ'

lemma graph_preconnected (F : ℝ → ℝ) (hJ : ∀ K, KP K → ∃ x, (x, F x) ∈ K) :
    IsPreconnected (GS F) := by
  intro u v hu hv hcov hSu hSv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsep1 : Disjoint (closure (GS F ∩ u)) (GS F ∩ v) := by
    rw [Set.disjoint_left]; intro p hpA hpB
    obtain ⟨q, hqv, hqA⟩ := mem_closure_iff.1 hpA v hv hpB.2
    have : q ∈ GS F ∩ (u ∩ v) := ⟨hqA.1, hqA.2, hqv⟩
    rw [hne] at this; exact this
  have hsep2 : Disjoint (GS F ∩ u) (closure (GS F ∩ v)) := by
    rw [Set.disjoint_right]; intro p hpB hpA
    obtain ⟨q, hqu, hqB⟩ := mem_closure_iff.1 hpB u hu hpA.2
    have : q ∈ GS F ∩ (u ∩ v) := ⟨hqB.1, hqu, hqB.2⟩
    rw [hne] at this; exact this
  have hdisj := CompletelyNormalSpace.completely_normal hsep1 hsep2
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := separatedNhds_iff_disjoint.2 hdisj
  have hcovUV : ∀ x, (x, F x) ∈ U ∪ V := fun x => by
    rcases hcov (show (x, F x) ∈ GS F from rfl) with h | h
    · exact Or.inl (hAU ⟨rfl, h⟩)
    · exact Or.inr (hBV ⟨rfl, h⟩)
  obtain ⟨a, haS, hau⟩ := hSu
  obtain ⟨b0, hbS, hbv⟩ := hSv
  have ha : (a.1, F a.1) ∈ U := by
    have : a = (a.1, F a.1) := Prod.ext rfl haS
    rw [← this]; exact hAU ⟨haS, hau⟩
  have hb : (b0.1, F b0.1) ∈ V := by
    have : b0 = (b0.1, F b0.1) := Prod.ext rfl hbS
    rw [← this]; exact hBV ⟨hbS, hbv⟩
  have hW : ∀ c d : ℝ, c < d → ∃ x ∈ Ioo c d, ∀ y, (x, y) ∈ U ∪ V := by
    intro c d hcd
    by_contra hc; push Not at hc
    obtain ⟨x, hx⟩ := hJ (U ∪ V)ᶜ ⟨(hU.union hV).isClosed_compl, c, d, hcd, fun x hx => by
      obtain ⟨y, hy⟩ := hc x hx
      exact ⟨(x, y), hy, rfl⟩⟩
    exact hx (hcovUV x)
  have hline : ∀ x, (∀ y, (x, y) ∈ U ∪ V) → (∀ y, (x, y) ∈ U) ∨ (∀ y, (x, y) ∈ V) := by
    intro x hx
    have hpc : IsPreconnected (range fun y : ℝ => (x, y)) :=
      isPreconnected_range (continuous_const.prodMk continuous_id)
    rcases hpc.subset_or_subset hU hV hUV (by rintro _ ⟨y, rfl⟩; exact hx y) with h | h
    · left; intro y; exact h ⟨y, rfl⟩
    · right; intro y; exact h ⟨y, rfl⟩
  have loc : ∀ (P Q : Set (ℝ × ℝ)), IsOpen P → Disjoint P Q →
      (∀ x, (∀ y, (x, y) ∈ U ∪ V) → (∀ y, (x, y) ∈ P) ∨ (∀ y, (x, y) ∈ Q)) →
      ∀ x0 y0, (x0, y0) ∈ P → ∃ δ > 0, ∀ x, |x - x0| < δ → (∀ y, (x, y) ∈ U ∪ V) →
        ∀ y, (x, y) ∈ P := by
    intro P Q hP hPQ hl x0 y0 hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hP _ hp
    refine ⟨δ, hδ, fun x hx hfull => ?_⟩
    have hin : (x, y0) ∈ P := hball (by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]; exact max_lt hx hδ)
    rcases hl x hfull with h | h
    · exact h
    · exact absurd (h y0) (Set.disjoint_left.1 hPQ hin)
  obtain ⟨δa, hδa, hA⟩ := loc U V hU hUV hline _ _ ha
  obtain ⟨c0, hc0, hc0full⟩ := hW (a.1 - δa) (a.1 + δa) (by linarith)
  have hc0U := hA c0 (abs_sub_lt_iff.2 ⟨by linarith [hc0.2], by linarith [hc0.1]⟩) hc0full
  obtain ⟨δb, hδb, hB⟩ := loc V U hV hUV.symm (fun x hx => (hline x hx).symm) _ _ hb
  obtain ⟨d0, hd0, hd0full⟩ := hW (b0.1 - δb) (b0.1 + δb) (by linarith)
  have hd0V := hB d0 (abs_sub_lt_iff.2 ⟨by linarith [hd0.2], by linarith [hd0.1]⟩) hd0full
  rcases lt_trichotomy c0 d0 with h | h | h
  · exact sweep F U V hU hV hUV hcovUV hW hline c0 d0 h hc0U hd0V
  · rw [h] at hc0U; exact Set.disjoint_left.1 hUV (hc0U 0) (hd0V 0)
  · exact sweep F V U hV hU hUV.symm (fun x => (hcovUV x).symm)
      (fun c d hcd => by
        obtain ⟨x, hx, hf⟩ := hW c d hcd
        exact ⟨x, hx, fun y => (hf y).symm⟩)
      (fun x hx => (hline x (fun y => (hx y).symm)).symm) d0 c0 h hd0V hc0U

def SG (F : ℝ →ₗ[ℚ] ℝ) : AddSubgroup (ℝ × ℝ) where
  carrier := GS F
  add_mem' := by
    intro a b ha hb
    simp only [GS, mem_setOf_eq] at *
    rw [Prod.snd_add, Prod.fst_add, map_add, ha, hb]
  zero_mem' := by simp [GS]
  neg_mem' := by
    intro a ha
    simp only [GS, mem_setOf_eq] at *
    rw [Prod.snd_neg, Prod.fst_neg, map_neg, ha]

end MO498994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498994.main) := by
  intro hmain
  obtain ⟨F, hJ⟩ := MO498994.exists_jones
  let H := MO498994.SG F
  have hpc : IsPreconnected ((H : Set (ℝ × ℝ))) := MO498994.graph_preconnected F hJ
  haveI hcs : ConnectedSpace H := Subtype.connectedSpace ⟨⟨0, H.zero_mem⟩, hpc⟩
  haveI : ConnectedSpace (Multiplicative H) := hcs
  have hemb : ∃ e : Multiplicative H → ℝ × ℝ, Topology.IsEmbedding e :=
    ⟨fun g => ((Multiplicative.toAdd g : H) : ℝ × ℝ), Topology.IsEmbedding.subtypeVal⟩
  have hres := hmain (Multiplicative H) hemb
  have hnlc := MO498994.not_lc F (map_zero F) hJ
  apply hnlc
  have key : LocallyCompactSpace (Multiplicative H) := by
    rcases hres with h | h | h | h | h
    · obtain ⟨h⟩ := h; exact h.isOpenEmbedding.locallyCompactSpace
    · obtain ⟨h⟩ := h; exact h.isOpenEmbedding.locallyCompactSpace
    · obtain ⟨h⟩ := h; exact h.isOpenEmbedding.locallyCompactSpace
    · obtain ⟨h⟩ := h
      haveI : LocallyCompactSpace {p : ℝ × ℝ // p ≠ 0} :=
        (isOpen_ne : IsOpen {p : ℝ × ℝ | p ≠ 0}).locallyCompactSpace
      exact h.isOpenEmbedding.locallyCompactSpace
    · obtain ⟨h⟩ := h; exact h.isOpenEmbedding.locallyCompactSpace
  exact key
