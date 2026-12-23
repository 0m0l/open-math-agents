import FormalConjectures.ErdosProblems.«761»

/-!
# Erdős Problem 761 — parts (ii) implies (i)

A shorter proof of the implication. If `ζ(G) ≥ m`, apply the hypothesis directly. Otherwise `G`
has a cocolouring with `n < m` colours. If `G` has no clique on `m * m` vertices, each clique
class has fewer than `m * m` vertices, giving a proper colouring with `n * (m * m)` colours,
which contradicts `χ(G) ≥ m * (m * m)`. Thus `G` contains a clique on `m * m` vertices. Inside
it, `m` disjoint cliques of size `m` form a graph with cochromatic number at least `m`; the
hypothesis applies and monotonicity of the dichromatic number under induced subgraphs finishes
the proof.
-/

open SimpleGraph Erdos761

private lemma dichrom_le {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ u v, G'.Adj u v → G.Adj (f u) (f v)) :
    dichromaticNumber G' ≤ dichromaticNumber G := by
  refine le_iInf₂ fun k hk => iInf₂_le k fun D' hD' => ?_
  let img (a b : V) := ∃ u v, f u = a ∧ f v = b ∧ G'.Adj u v
  have hD : (Digraph.mk fun a b => (∃ u v, f u = a ∧ f v = b ∧ D'.Adj u v) ∨
      (G.Adj a b ∧ ¬ img a b ∧ WellOrderingRel a b)).IsOrientation G := by
    refine ⟨?_, fun a b hab => ?_⟩
    · rintro a b (⟨u, v, rfl, rfl, h⟩ | ⟨h, -, -⟩)
      · exact hadj u v (hD'.1 u v h)
      · exact h
    · by_cases hi : img a b
      · obtain ⟨u, v, rfl, rfl, huv⟩ := hi
        refine ⟨?_, fun hn => ?_⟩
        · rintro (⟨u', v', hu', hv', h⟩ | ⟨-, hn, -⟩) (⟨u'', v'', hu'', hv'', h'⟩ | ⟨-, hn', -⟩)
          · rw [hf hu', hf hv'] at h; rw [hf hu'', hf hv''] at h'
            exact (hD'.2 u v huv).1 h h'
          · exact hn' ⟨v, u, rfl, rfl, huv.symm⟩
          · exact hn ⟨u, v, rfl, rfl, huv⟩
          · exact hn ⟨u, v, rfl, rfl, huv⟩
        · exact Or.inl ⟨u, v, rfl, rfl, (hD'.2 u v huv).2 fun h => hn (Or.inl ⟨v, u, rfl, rfl, h⟩)⟩
      · have hi' : ¬ img b a := fun ⟨u, v, hu, hv, h⟩ => hi ⟨v, u, hv, hu, h.symm⟩
        refine ⟨?_, fun hn => ?_⟩
        · rintro (⟨u, v, hu, hv, h⟩ | ⟨-, -, hr⟩) (⟨u', v', hu', hv', h'⟩ | ⟨-, -, hr'⟩)
          · exact hi ⟨u, v, hu, hv, hD'.1 u v h⟩
          · exact hi ⟨u, v, hu, hv, hD'.1 u v h⟩
          · exact hi' ⟨u', v', hu', hv', hD'.1 u' v' h'⟩
          · exact asymm_of WellOrderingRel hr hr'
        · rcases trichotomous_of WellOrderingRel a b with hr | rfl | hr
          · exact Or.inr ⟨hab, hi, hr⟩
          · exact (G.ne_of_adj hab rfl).elim
          · exact (hn (Or.inr ⟨hab.symm, hi', hr⟩)).elim
  obtain ⟨c, hc⟩ := hk _ hD
  exact ⟨c ∘ f, fun i v h => hc i (f v) (Relation.TransGen.lift f
    (fun a b hab => ⟨hab.1, hab.2.1, Or.inl ⟨a, b, rfl, rfl, hab.2.2⟩⟩) v v h)⟩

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

theorem OMA.solution : type_of% @Erdos761.erdos_761.variants.parts_ii_imp_i := by
  intro hii k
  obtain ⟨m, hm⟩ := hii k
  refine ⟨m * (m * m), fun V _ G hχ => ?_⟩
  classical
  by_cases hζ : (m : ℕ∞) ≤ G.cochromaticNumber
  · obtain ⟨H, hH⟩ := hm V G hζ
    exact hH.trans (dichrom_le Subtype.val Subtype.val_injective fun _ _ h => H.coe_adj_sub _ _ h)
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
    refine hH.trans (dichrom_le (fun v : H.verts => φ (finProdFinEquiv v.1.down))
      (φ.injective.comp (finProdFinEquiv.injective.comp (ULift.down_injective.comp Subtype.val_injective)))
      fun u v huv => φ.toHom.map_adj (by
        simp [SimpleGraph.top_adj]; intro h
        exact (H.coe_adj_sub u v huv).2 (congrArg (fun x => x.down.2) h)))
