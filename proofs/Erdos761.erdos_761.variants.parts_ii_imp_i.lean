import FormalConjectures.ErdosProblems.«761»

/-! Shorter proof of `Erdos761.erdos_761.variants.parts_ii_imp_i`, constructing the `m` disjoint
`K_m` blocks directly on `Fin m × Fin m` instead of transporting a quotient graph onto `V`. -/

private lemma dicolorable_mono {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ u v, G'.Adj u v → G.Adj (f u) (f v))
    {k : ℕ} (h : Erdos761.Dicolorable G k) : Erdos761.Dicolorable G' k := by
  intro D' hD'
  have hD : (Digraph.mk fun a b : V => (∃ u v, f u = a ∧ f v = b ∧ D'.Adj u v) ∨
      (G.Adj a b ∧ (¬ ∃ u v, f u = a ∧ f v = b ∧ G'.Adj u v) ∧ WellOrderingRel a b)).IsOrientation G := by
    refine ⟨by rintro a b (⟨u, v, rfl, rfl, huv⟩ | ⟨hab, -⟩); exacts [hadj u v (hD'.1 u v huv), hab],
      fun a b hab => ?_⟩
    by_cases himg : ∃ u v, f u = a ∧ f v = b ∧ G'.Adj u v
    · obtain ⟨u, v, rfl, rfl, huv⟩ := himg
      refine ⟨?_, fun hn => by
        by_contra hcon
        exact hn (Or.inl ⟨v, u, rfl, rfl, by by_contra h3; exact hcon (Or.inl ⟨u, v, rfl, rfl, (hD'.2 u v huv).2 h3⟩)⟩)⟩
      rintro (⟨u', v', hu', hv', h1⟩ | ⟨-, hn, -⟩) (⟨u'', v'', hu'', hv'', h2⟩ | ⟨-, hn', -⟩)
      · exact ((hD'.2 u v huv).1 (hf hu' ▸ hf hv' ▸ h1)) (hf hu'' ▸ hf hv'' ▸ h2)
      · exact hn' ⟨v, u, rfl, rfl, huv.symm⟩
      · exact hn ⟨u, v, rfl, rfl, huv⟩
      · exact hn ⟨u, v, rfl, rfl, huv⟩
    · have himg' : ¬ ∃ u v, f u = b ∧ f v = a ∧ G'.Adj u v := fun ⟨u, v, hu, hv, h⟩ => himg ⟨v, u, hv, hu, h.symm⟩
      refine ⟨?_, fun hn => ?_⟩
      · rintro (⟨u, v, hu, hv, h1⟩ | ⟨-, -, hr⟩) (⟨u', v', hu', hv', h2⟩ | ⟨-, -, hr'⟩)
        · exact himg ⟨u, v, hu, hv, hD'.1 u v h1⟩
        · exact himg ⟨u, v, hu, hv, hD'.1 u v h1⟩
        · exact himg' ⟨u', v', hu', hv', hD'.1 u' v' h2⟩
        · exact asymm_of WellOrderingRel hr hr'
      · rcases trichotomous_of WellOrderingRel a b with hr | rfl | hr
        · exact Or.inr ⟨hab, himg, hr⟩
        · exact absurd rfl (G.ne_of_adj hab)
        · exact absurd (Or.inr ⟨hab.symm, himg', hr⟩) hn
  obtain ⟨c, hc⟩ := h _ hD
  exact ⟨c ∘ f, fun i v hcyc => hc i (f v) (Relation.TransGen.lift f
    (fun a b hab => ⟨hab.1, hab.2.1, Or.inl ⟨a, b, rfl, rfl, hab.2.2⟩⟩) v v hcyc)⟩

private lemma colorable_of_cocolorable {V : Type*} (G : SimpleGraph V) {n N : ℕ} (hN : 0 < N)
    (hco : G.Cocolorable n) (hfree : G.CliqueFree N) : G.Colorable (n * N) := by
  classical
  obtain ⟨c, hc⟩ := hco
  have hex : ∀ i : Fin n, ∃ e : V → Fin N, ∀ v w, G.induce {x | c x = i} = ⊤ →
      c v = i → c w = i → e v = e w → v = w := fun i => by
    by_cases htop : G.induce {x | c x = i} = ⊤
    · rcases Function.Embedding.total (↥{x | c x = i}) (Fin N) with ⟨⟨emb⟩⟩ | ⟨⟨emb⟩⟩
      · refine ⟨fun v => if hv : c v = i then emb ⟨v, hv⟩ else ⟨0, hN⟩, fun v w _ hv hw h => ?_⟩
        simp only [dif_pos hv, dif_pos hw] at h
        exact congrArg Subtype.val (emb.injective h)
      · exact ((SimpleGraph.cliqueFree_iff.1 hfree).false ⟨⟨fun a => (emb a).1, fun {a b} hab => by
          change (G.induce {x | c x = i}).Adj (emb a) (emb b)
          rw [htop]; exact fun h => (SimpleGraph.top_adj a b).1 hab (emb.injective h)⟩,
          fun a b h => emb.injective (Subtype.ext h)⟩).elim
    · exact ⟨fun _ => ⟨0, hN⟩, fun _ _ h => absurd h htop⟩
  choose e he using hex
  simpa using (SimpleGraph.Coloring.mk (fun v => (c v, e (c v) v)) fun {v w} hadj h => by
    have h1 : c v = c w := congrArg Prod.fst h
    have h2 : e (c v) v = e (c v) w := h1 ▸ congrArg Prod.snd h
    rcases hc (c v) with hbot | htop
    · have h3 : (G.induce {x | c x = c v}).Adj ⟨v, rfl⟩ ⟨w, h1.symm⟩ := hadj
      rw [hbot] at h3; exact h3
    · exact G.ne_of_adj hadj (he (c v) v w htop rfl h1.symm h2)).colorable

private lemma dichromatic_mono {V W : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hle : ∀ x y, G₁.Adj x y → G.Adj (f x) (f y))
    (H : G₁.Subgraph) : Erdos761.dichromaticNumber H.coe ≤ Erdos761.dichromaticNumber G :=
  le_iInf₂ fun j hj => iInf₂_le j (dicolorable_mono (f ∘ Subtype.val)
    (hf.comp Subtype.val_injective) (fun u v huv => hle _ _ (H.coe_adj_sub u v huv)) hj)

theorem OMA.solution : type_of% @Erdos761.erdos_761.variants.parts_ii_imp_i := by
  intro hii k
  obtain ⟨m, hm⟩ := hii k
  refine ⟨m * (m * m), fun V _ G hχ => ?_⟩
  classical
  by_cases hζ : (m : ℕ∞) ≤ G.cochromaticNumber
  · obtain ⟨H, hH⟩ := hm V G hζ
    exact hH.trans (dichromatic_mono id Function.injective_id (fun _ _ h => h) H)
  · have ⟨n, hn, hnm⟩ : ∃ n : ℕ, G.Cocolorable n ∧ n < m := by
      by_contra hcon; exact hζ (le_iInf₂ fun n hn => by
        exact_mod_cast not_lt.1 fun h => hcon ⟨n, hn, h⟩)
    have hmpos : 0 < m := by omega
    have hmm : 0 < m * m := Nat.mul_pos hmpos hmpos
    have hnotfree : ¬ G.CliqueFree (m * m) := fun hfree => by
      have h3 : m * (m * m) ≤ n * (m * m) := by
        exact_mod_cast hχ.trans (colorable_of_cocolorable G hmm hn hfree).chromaticNumber_le
      exact (Nat.mul_lt_mul_of_pos_right hnm hmm).not_ge h3
    obtain ⟨φ⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained (m * m)).1 hnotfree
    let G₁ : SimpleGraph (ULift (Fin m × Fin m)) :=
      { Adj := fun a b => a.down.1 = b.down.1 ∧ a.down.2 ≠ b.down.2
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.2 rfl⟩ }
    have hζ₁ : (m : ℕ∞) ≤ G₁.cochromaticNumber := le_iInf₂ fun n' ⟨c, hc⟩ => by
      have hinj : Function.Injective (fun a : ULift (Fin m × Fin m) =>
          ((c a, if G₁.induce {v | c v = c a} = ⊥ then a.down.1 else a.down.2) : Fin n' × Fin m)) := by
        intro a b hab
        have h1 : c a = c b := congrArg Prod.fst hab
        have h2 := congrArg Prod.snd hab
        simp only at h2; rw [← h1] at h2
        by_contra hne
        by_cases hbot : G₁.induce {v | c v = c a} = ⊥
        · rw [if_pos hbot, if_pos hbot] at h2
          have h3 : (G₁.induce {v | c v = c a}).Adj ⟨a, rfl⟩ ⟨b, h1.symm⟩ :=
            ⟨h2, fun h => hne (ULift.ext _ _ (Prod.ext h2 h))⟩
          rw [hbot] at h3; exact h3
        · rw [if_neg hbot, if_neg hbot] at h2
          have h3 : (G₁.induce {v | c v = c a}).Adj ⟨a, rfl⟩ ⟨b, h1.symm⟩ := by
            rw [(hc _).resolve_left hbot]
            exact fun h => hne (congrArg Subtype.val h)
          exact h3.2 h2
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin] at hcard
      exact_mod_cast Nat.le_of_mul_le_mul_right hcard hmpos
    obtain ⟨H, hH⟩ := hm (ULift (Fin m × Fin m)) G₁ hζ₁
    exact hH.trans (dichromatic_mono (φ ∘ finProdFinEquiv ∘ ULift.down)
      (φ.injective.comp (finProdFinEquiv.injective.comp ULift.down_injective))
      (fun a b hab => φ.toHom.map_adj (by
        simp [SimpleGraph.top_adj]; intro h; exact hab.2 (congrArg (fun x => x.down.2) h))) H)
