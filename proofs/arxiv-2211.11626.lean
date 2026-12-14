import OMAStatements.S_arxiv_2211_11626
import Mathlib

namespace OMA.W181
open OMA.S_arxiv_2211_11626 Module Submodule

lemma pair_rank {R M : Type*} [Field R] [AddCommGroup M] [Module R M] (a b : M) :
    LinearIndependent R ![a, b] ↔ finrank R (span R ({a, b} : Set M)) = 2 := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.range_cons_cons_empty]
  simp [eq_comm]

lemma image_rank (K : Type) [Field K] [Algebra F K] (g : (V × V) →ₗ[F] (Fin 4 → K))
    (p q : V × V) :
    imageRank K g (span F {p, q}) = finrank K (span K ({g p, g q} : Set (Fin 4 → K))) := by
  unfold imageRank
  rw [← Submodule.map_coe, Submodule.map_span, Set.image_pair, Submodule.span_span_of_tower]

lemma summand_fst (p q : V × V) :
    summandRank ((span F ({p, q} : Set (V × V))).map (LinearMap.fst F V V)) =
      finrank E (span E ({p.1, q.1} : Set V)) := by
  unfold summandRank
  rw [Submodule.map_span, Set.image_pair, Submodule.span_span_of_tower]
  rfl

lemma summand_snd (p q : V × V) :
    summandRank ((span F ({p, q} : Set (V × V))).map (LinearMap.snd F V V)) =
      finrank E (span E ({p.2, q.2} : Set V)) := by
  unfold summandRank
  rw [Submodule.map_span, Set.image_pair, Submodule.span_span_of_tower]
  rfl

lemma not_SI (p q : V × V) (hind : LinearIndependent F ![p, q])
    (h : finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) < 2) :
    ¬ sumIndependent (span F {p, q}) := by
  intro hS
  have := hS _ le_rfl
  rw [summand_fst, summand_snd, (pair_rank p q).1 hind] at this
  omega

lemma pos_of_mem {S : Submodule F V} {w : V} (hw : w ∈ S) (h0 : w ≠ 0) :
    1 ≤ summandRank S := by
  unfold summandRank
  have : 0 < finrank E (span E (S : Set V)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨w, Submodule.subset_span hw⟩, fun h => h0 (congrArg Subtype.val h)⟩
  omega

lemma SI (p q : V × V) (hind : LinearIndependent F ![p, q])
    (h : 2 ≤ finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V))) :
    sumIndependent (span F {p, q}) := by
  intro W hW
  have hU : finrank F (span F ({p, q} : Set (V × V))) = 2 := (pair_rank p q).1 hind
  have hWle : finrank F W ≤ finrank F (span F ({p, q} : Set (V × V))) := Submodule.finrank_mono hW
  by_cases h2 : finrank F W = 2
  · have : W = span F {p, q} := Submodule.eq_of_le_of_finrank_eq hW (h2.trans hU.symm)
    subst this
    rw [summand_fst, summand_snd]; omega
  by_cases h0 : finrank F W = 0
  · omega
  have hne : W ≠ ⊥ := by intro hb; apply h0; rw [hb]; exact finrank_bot F (V × V)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases h1 : w.1 = 0
  · have h2' : w.2 ≠ 0 := fun h => hw0 (Prod.ext h1 h)
    have := pos_of_mem (Submodule.mem_map_of_mem (f := LinearMap.snd F V V) hwW) h2'
    omega
  · have := pos_of_mem (Submodule.mem_map_of_mem (f := LinearMap.fst F V V) hwW) h1
    omega

lemma dep_scalar {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {x y : M} (hx : x ≠ 0)
    (h : ¬ LinearIndependent K ![x, y]) : ∃ c : K, y = c • x := by
  rw [LinearIndependent.pair_iff' hx] at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.symm⟩

lemma alg {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (x1 x2 x3 x4 : M)
    (I1 : LinearIndependent K ![x1, x3])
    (D1 : ¬ LinearIndependent K ![x1, x2]) (D2 : ¬ LinearIndependent K ![x3, x4])
    (D3 : ¬ LinearIndependent K ![x1 + x3, x2 + x4])
    (D4 : ¬ LinearIndependent K ![x1 + x4, x2 + x3 + x4]) :
    ∃ c : K, x2 = c • x1 ∧ c * c = 1 + c := by
  have hx1 : x1 ≠ 0 := by simpa using I1.ne_zero 0
  have hx3 : x3 ≠ 0 := by simpa using I1.ne_zero 1
  obtain ⟨c, rfl⟩ := dep_scalar hx1 D1
  obtain ⟨d, rfl⟩ := dep_scalar hx3 D2
  rw [LinearIndependent.pair_iff] at I1 D3 D4
  push Not at D3 D4
  obtain ⟨s, t, h3, h3'⟩ := D3
  obtain ⟨s', t', h4, h4'⟩ := D4
  have e3 := I1 (s + t * c) (s + t * d) (by rw [← h3]; module)
  have e4 := I1 (s' + t' * c) (s' * d + t' + t' * d) (by rw [← h4]; module)
  have ht : t ≠ 0 := by
    intro ht; subst ht; apply h3' (by simpa using e3.1); rfl
  have ht' : t' ≠ 0 := by
    intro ht; subst ht; apply h4' (by simpa using e4.1); rfl
  have hcd : c = d := by
    have : t * (c - d) = 0 := by linear_combination e3.1 - e3.2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · exact sub_eq_zero.1 h
  subst hcd
  refine ⟨c, rfl, ?_⟩
  have : t' * (c * c - 1 - c) = 0 := by linear_combination c * e4.1 - e4.2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht'
  · linear_combination h

lemma two_R (R : Type*) [Ring R] [Algebra F R] : (2 : R) = 0 := by
  have := map_ofNat (algebraMap F R) 2
  rw [← this]
  exact (algebraMap F R).map_zero ▸ congrArg (algebraMap F R) (by decide)

lemma two_E : (2 : E) = 0 := two_R E

lemma exists_omega : ∃ w : E, w ≠ 0 ∧ w ≠ 1 ∧ w * w = 1 + w := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have : ∃ w : E, w ≠ 0 ∧ w ≠ 1 := by
    by_contra hne
    push Not at hne
    have hsub : (Finset.univ : Finset E) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [hne x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hc] at this
    have h2 := Finset.card_le_two (a := (0 : E)) (b := 1)
    omega
  obtain ⟨w, h0, h1⟩ := this
  refine ⟨w, h0, h1, ?_⟩
  have h4 : w ^ 4 = w := by rw [← hc]; exact FiniteField.pow_card w
  have : w * (w - 1) * (w * w + w + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h0
    · exact absurd (sub_eq_zero.1 h) h1
  · linear_combination h - (w + 1) * two_E

lemma F_indep (p q : V × V) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    LinearIndependent F ![p, q] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h01 : ∀ s : F, s = 0 ∨ s = 1 := by decide
  rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl <;> simp_all

lemma rank_le_one (u v : V) (e : E) (h : v = e • u) :
    finrank E (span E ({u, v} : Set V)) ≤ 1 := by
  have : span E ({u, v} : Set V) ≤ span E {u} := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Submodule.mem_span_singleton_self x
    · rw [h]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  refine (Submodule.finrank_mono this).trans ?_
  have := finrank_span_le_card (R := E) ({u} : Set V)
  simpa using this

lemma rank_zero : finrank E (span E ({0, 0} : Set V)) = 0 := by
  simp

lemma rank_pos (u v : V) (h : u ≠ 0) : 1 ≤ finrank E (span E ({u, v} : Set V)) := by
  have : 0 < finrank E (span E ({u, v} : Set V)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨u, Submodule.subset_span (by simp)⟩, fun h' => h (congrArg Subtype.val h')⟩
  omega

lemma lt_two_a (u v : V) (e : E) (h : v = e • u) :
    finrank E (span E ({u, v} : Set V)) + finrank E (span E ({0, 0} : Set V)) < 2 := by
  have := rank_le_one u v e h
  rw [rank_zero]; omega

lemma lt_two_b (u v : V) (e : E) (h : v = e • u) :
    finrank E (span E ({0, 0} : Set V)) + finrank E (span E ({u, v} : Set V)) < 2 := by
  have := rank_le_one u v e h
  rw [rank_zero]; omega

lemma lt_two_a' (p q : V × V) (e : E) (hp : p.2 = 0) (hq : q.2 = 0) (h : q.1 = e • p.1) :
    finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) < 2 := by
  rw [hp, hq]; exact lt_two_a _ _ e h

lemma lt_two_b' (p q : V × V) (e : E) (hp : p.1 = 0) (hq : q.1 = 0) (h : q.2 = e • p.2) :
    finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) < 2 := by
  rw [hp, hq]; exact lt_two_b _ _ e h

lemma two_le_of (p q : V × V) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    2 ≤ finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) := by
  have := rank_pos p.1 q.1 h1
  have := rank_pos p.2 q.2 h2
  omega

lemma e13_indep : LinearIndependent E ![((1 : E), (0 : E)), ((0 : E), (1 : E))] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  simpa [Prod.ext_iff] using h

end OMA.W181

open OMA.S_arxiv_2211_11626 OMA.W181 Module Submodule in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main := by
  intro K _ _ _ hex
  obtain ⟨g, hg⟩ := hex
  obtain ⟨ω, hω0, hω1, hωω⟩ := exists_omega
  have hω1' : (1 : E) + ω ≠ 0 := by
    intro h; apply hω1; linear_combination h - two_E
  have hω1'' : ω + 1 ≠ 0 := by rwa [add_comm]
  have dep : ∀ p q : V × V, p ≠ 0 → q ≠ 0 → p + q ≠ 0 →
      finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) < 2 →
      ¬ LinearIndependent K ![g p, g q] := by
    intro p q hp hq hpq hr hK
    have hpq' := F_indep p q hp hq hpq
    apply not_SI p q hpq' hr
    rw [hg, image_rank, (pair_rank _ _).1 hK, (pair_rank _ _).1 hpq']
  have ind : ∀ p q : V × V, p ≠ 0 → q ≠ 0 → p + q ≠ 0 →
      2 ≤ finrank E (span E ({p.1, q.1} : Set V)) + finrank E (span E ({p.2, q.2} : Set V)) →
      LinearIndependent K ![g p, g q] := by
    intro p q hp hq hpq hr
    have hpq' := F_indep p q hp hq hpq
    have hs := SI p q hpq' hr
    rw [hg, image_rank, (pair_rank _ _).1 hpq'] at hs
    exact (pair_rank _ _).2 hs
  have he1 : ((1 : E), (0 : E)) ≠ 0 := by simp [Prod.ext_iff]
  have hr2 : finrank E (span E ({((1 : E), (0 : E)), ((0 : E), (1 : E))} : Set V)) = 2 :=
    (pair_rank _ _).1 e13_indep
  -- first copy
  have D1a := dep (((1 : E), (0 : E)), 0) ((ω • ((1 : E), (0 : E))), 0)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_a' _ _ ω (by simp) (by simp) rfl)
  have D2a := dep (((0 : E), (1 : E)), 0) ((ω • ((0 : E), (1 : E))), 0)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_a' _ _ ω (by simp) (by simp) rfl)
  have D3a := dep ((((1 : E), (0 : E)), 0) + (((0 : E), (1 : E)), 0))
    (((ω • ((1 : E), (0 : E))), 0) + ((ω • ((0 : E), (1 : E))), 0))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_a' _ _ ω (by simp) (by simp) (by simp [Prod.ext_iff]))
  have D4a := dep ((((1 : E), (0 : E)), 0) + ((ω • ((0 : E), (1 : E))), 0))
    (((ω • ((1 : E), (0 : E))), 0) + (((0 : E), (1 : E)), 0) + ((ω • ((0 : E), (1 : E))), 0))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_a' _ _ ω (by simp) (by simp) (by simp [Prod.ext_iff, hωω]))
  have I1a := ind (((1 : E), (0 : E)), 0) (((0 : E), (1 : E)), 0)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp only [rank_zero]; exact hr2.ge)
  -- second copy
  have D1b := dep (0, ((1 : E), (0 : E))) (0, (ω • ((1 : E), (0 : E))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_b' _ _ ω (by simp) (by simp) rfl)
  have D2b := dep (0, ((0 : E), (1 : E))) (0, (ω • ((0 : E), (1 : E))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_b' _ _ ω (by simp) (by simp) rfl)
  have D3b := dep ((0, ((1 : E), (0 : E))) + (0, ((0 : E), (1 : E))))
    ((0, (ω • ((1 : E), (0 : E)))) + (0, (ω • ((0 : E), (1 : E)))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_b' _ _ ω (by simp) (by simp) (by simp [Prod.ext_iff]))
  have D4b := dep ((0, ((1 : E), (0 : E))) + (0, (ω • ((0 : E), (1 : E)))))
    ((0, (ω • ((1 : E), (0 : E)))) + (0, ((0 : E), (1 : E))) + (0, (ω • ((0 : E), (1 : E)))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (lt_two_b' _ _ ω (by simp) (by simp) (by simp [Prod.ext_iff, hωω]))
  have I1b := ind (0, ((1 : E), (0 : E))) (0, ((0 : E), (1 : E)))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp only [rank_zero, zero_add]; exact hr2.ge)
  -- cross pairs
  have J1 := ind ((((1 : E), (0 : E)), 0) + (0, ((1 : E), (0 : E))))
    (((ω • ((1 : E), (0 : E))), 0) + (0, (ω • ((1 : E), (0 : E)))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (two_le_of _ _ (by simp) (by simp))
  have J2 := ind ((((1 : E), (0 : E)), 0) + (0, ((1 : E), (0 : E))))
    (((ω • ((1 : E), (0 : E))), 0) + (0, ((1 : E), (0 : E))) + (0, (ω • ((1 : E), (0 : E)))))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff, hω0]) (by simp [Prod.ext_iff, hω1'])
    (two_le_of _ _ (by simp) (by simp))
  simp only [map_add] at D3a D4a D3b D4b J1 J2
  obtain ⟨c, hc2, hc⟩ := alg _ _ _ _ I1a D1a D2a D3a D4a
  obtain ⟨c', hc2', hc'⟩ := alg _ _ _ _ I1b D1b D2b D3b D4b
  rw [hc2, hc2'] at J1 J2
  rw [LinearIndependent.pair_iff] at J1 J2
  have hK2 := two_R K
  have hne1 : c ≠ c' := by
    intro h; subst h
    have := J1 c (-1) (by module)
    exact one_ne_zero (neg_eq_zero.1 this.2)
  have hne2 : c ≠ 1 + c' := by
    intro h; subst h
    have := J2 (1 + c') (-1) (by module)
    exact one_ne_zero (neg_eq_zero.1 this.2)
  have : (c - c') * (c - 1 - c') = 0 := by
    linear_combination hc + hc' + (1 + c' - c * c') * hK2
  rcases mul_eq_zero.1 this with h | h
  · exact hne1 (sub_eq_zero.1 h)
  · exact hne2 (by linear_combination h)
