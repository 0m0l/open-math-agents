import FormalConjectures.ErdosProblems.«1032»

section
open Filter SimpleGraph Finset
open scoped Classical SimpleGraph

private def J (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj
    | .inl u, .inl v => (cycleGraph m).Adj u v
    | .inr u, .inr v => (cycleGraph m).Adj u v
    | _, _ => True
  symm := ⟨fun {u v} h => by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact (cycleGraph m).irrefl h⟩

private def P {k : ℕ} (r u : Fin (k + 3)) : Fin 2 := ⟨(u - r).val % 2, Nat.mod_lt _ (by decide)⟩

private lemma Pc {k : ℕ} {r u v : Fin (k + 3)} (h : (cycleGraph (k + 3)).Adj u v) (he : P r u = P r v) :
    (u + 1 = v ∧ v = r) ∨ (v + 1 = u ∧ u = r) := by
  have st {a b : Fin (k + 3)} (hs : a + 1 = b) (hp : P r a = P r b) : b = r := by
    have h1 : b - r = (a - r) + 1 := by rw [← hs]; abel
    have h2 : (b - r).val = ((a - r).val + 1) % (k + 3) := by rw [h1, Fin.val_add, Fin.val_one]
    have h3 : (a - r).val % 2 = (b - r).val % 2 := congrArg Fin.val hp
    by_cases hlt : (a - r).val + 1 < k + 3
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : (a - r).val + 1 = k + 3 := by have := (a - r).isLt; omega
      exact sub_eq_zero.1 (Fin.ext (by simp [h2, this]))
  have hs : u + 1 = v ∨ v + 1 = u := by simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).1 h
  exact hs.imp (fun s => ⟨s, st s he⟩) (fun s => ⟨s, st s he.symm⟩)

private lemma Js {m : ℕ} {x y : Fin m ⊕ Fin m} (h : (J m).Adj x y) : (J m).Adj x.swap y.swap := by cases x <;> cases y <;> exact h

private lemma Jc (m : ℕ) (hm : 2 ≤ m) (hodd : Odd m) : (J m).chromaticNumber = 6 := by
  apply le_antisymm
  · let tri := cycleGraph.tricoloring m hm
    refine Colorable.chromaticNumber_le ⟨Coloring.mk (fun x => finSumFinEquiv (Sum.map tri tri x)) fun {x y} h e => ?_⟩
    have he := finSumFinEquiv.injective e; cases x <;> cases y <;> simp at he <;> exact tri.valid h he
  · change ((6 : ℕ) : ℕ∞) ≤ (J m).chromaticNumber
    refine (le_chromaticNumber_iff_not_colorable (by decide)).2 fun ⟨C⟩ => ?_
    have n3 (c : Fin m → Fin 5) (hc : ∀ u v, (cycleGraph m).Adj u v → c u ≠ c v) : 3 ≤ #(univ.image c) := by
      let D : (cycleGraph m).Coloring (univ.image c) := Coloring.mk (fun u => ⟨c u, mem_image_of_mem _ (mem_univ u)⟩) (fun {u v} h e => hc u v h (congrArg Subtype.val e))
      have h := D.colorable.chromaticNumber_le; rw [chromaticNumber_cycleGraph_of_odd m hm hodd, Fintype.card_coe] at h; exact_mod_cast h
    let L := univ.image (fun u : Fin m => C (.inl u)); let R := univ.image (fun u : Fin m => C (.inr u))
    have hd : Disjoint L R := disjoint_left.2 fun _ hx hy => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 hx; obtain ⟨v, _, hv⟩ := mem_image.1 hy
      exact C.valid (show (J m).Adj (.inl u) (.inr v) from trivial) hv.symm
    have h5 : #(L ∪ R) ≤ 5 := by simpa using card_le_univ (L ∪ R)
    rw [card_union_of_disjoint hd] at h5
    have : 3 ≤ #L := n3 (fun u => C (.inl u)) (fun _ _ h => C.valid h)
    have : 3 ≤ #R := n3 (fun u => C (.inr u)) (fun _ _ h => C.valid h)
    omega

private lemma Je {k : ℕ} {a b : Fin (k + 3) ⊕ Fin (k + 3)} (hab : (J (k + 3)).Adj a b) :
    ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(a, b) → (J (k + 3)).Adj x y → f x ≠ f y := by
  have hl {u v : Fin (k + 3)} (huv : (cycleGraph (k + 3)).Adj u v) :
      ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl u, .inl v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    have hst {p q : Fin (k + 3)} (hpq : p + 1 = q) :
        ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl p, .inl q) → (J (k + 3)).Adj x y → f x ≠ f y := by
      let tri := cycleGraph.tricoloring (k + 3) (by omega)
      refine ⟨fun x => finSumFinEquiv (Sum.map (P q) tri x), fun x y hp h e => ?_⟩
      have he := finSumFinEquiv.injective e; cases x <;> cases y <;> simp_all
      · rcases Pc h he with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
        · exact hp.1 (add_right_cancel (hs.trans hpq.symm)) rfl
        · exact hp.2 rfl (add_right_cancel (hs.trans hpq.symm))
      · exact tri.valid h he
    rcases (by simpa [sub_eq_iff_eq_add, add_comm, eq_comm, or_comm] using (cycleGraph_adj (n := k + 1)).1 huv : u + 1 = v ∨ v + 1 = u) with h | h
    · exact hst h
    · obtain ⟨f, hf⟩ := hst h; exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
  have hc (u v : Fin (k + 3)) : ∃ f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5, ∀ x y, s(x, y) ≠ s(.inl u, .inr v) → (J (k + 3)).Adj x y → f x ≠ f y := by
    let f : Fin (k + 3) ⊕ Fin (k + 3) → Fin 5
      | .inl w => if w = u then ⟨4, by decide⟩ else ⟨(P u w).val, by omega⟩
      | .inr w => if w = v then ⟨4, by decide⟩ else ⟨(P v w).val + 2, by omega⟩
    have hsm (r x y : Fin (k + 3)) (h : (cycleGraph (k + 3)).Adj x y) (hx : x ≠ r) (hy : y ≠ r) (e : (P r x).val = (P r y).val) : False :=
      (Pc h (Fin.ext e)).elim (fun c => hy c.2) (fun c => hx c.2)
    refine ⟨f, fun x y hp h e => ?_⟩; have ev := congrArg Fin.val e
    rcases x with x | x <;> rcases y with y | y
    · by_cases hx : x = u <;> by_cases hy : y = u <;> simp [f, hx, hy] at ev
      · exact (cycleGraph (k + 3)).irrefl ((hx.trans hy.symm) ▸ h)
      · have := (P u y).isLt; omega
      · have := (P u x).isLt; omega
      · exact hsm u x y h hx hy ev
    · by_cases hx : x = u <;> by_cases hy : y = v <;> simp [f, hx, hy] at ev
      · exact hp (by rw [hx, hy])
      · have := (P v y).isLt; omega
      · have := (P u x).isLt; omega
      · have := (P u x).isLt; have := (P v y).isLt; omega
    · by_cases hx : x = v <;> by_cases hy : y = u <;> simp [f, hx, hy] at ev
      · exact hp (by rw [hx, hy, Sym2.eq_swap])
      · have := (P u y).isLt; omega
      · have := (P v x).isLt; omega
      · have := (P v x).isLt; have := (P u y).isLt; omega
    · by_cases hx : x = v <;> by_cases hy : y = v <;> simp [f, hx, hy] at ev
      · exact (cycleGraph (k + 3)).irrefl ((hx.trans hy.symm) ▸ h)
      · have := (P v y).isLt; omega
      · have := (P v x).isLt; omega
      · exact hsm v x y h hx hy ev
  rcases a with u | u <;> rcases b with v | v
  · exact hl hab
  · exact hc u v
  · obtain ⟨f, hf⟩ := hc v u; exact ⟨f, fun x y hp => hf x y (by rwa [Sym2.eq_swap (a := Sum.inl v)])⟩
  · obtain ⟨f, hf⟩ := hl (u := u) (v := v) hab; exact ⟨fun x => f x.swap, fun x y hp h => hf _ _ (fun he => hp (by simpa using congrArg (Sym2.map Sum.swap) he)) (Js h)⟩

theorem OMA.solution : type_of% @Erdos1032.erdos_1032.variants.dirac_six := frequently_atTop.2 fun N => by
  let k := 2 * N; let m := k + 3; let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let G := (J m).comap e; let iso : G ≃g J m := Iso.comap e _
  have hχ : G.chromaticNumber = 6 := (chromaticNumber_congr iso).trans (Jc m (by omega) ⟨N + 1, by dsimp [m, k]; omega⟩)
  refine ⟨m + m, by dsimp [m, k]; omega, G, ⟨⟨hχ, fun r => ?_⟩, ?_⟩, ?_⟩
  · let S := (⊤ : G.Subgraph).deleteVerts ({r} : Set (Fin (m + m)))
    change S.coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr (Subgraph.topIso (G := G)), hχ]
    obtain ⟨f, hf⟩ := Je (show (J m).Adj (iso r) (iso r).swap by cases iso r <;> trivial)
    have hcol : S.coe.Colorable 5 := ⟨Coloring.mk (fun x => f (iso x.val)) fun {u v} h => by
      have hu : iso u.val ≠ iso r := fun he => (by simpa [S] using u.property : u.val ≠ r) (iso.injective he)
      have hv : iso v.val ≠ iso r := fun he => (by simpa [S] using v.property : v.val ≠ r) (iso.injective he)
      exact hf _ _ (fun he => (Sym2.eq_iff.1 he).elim (fun h1 => hu h1.1) fun h2 => hv h2.2) (iso.toHom.map_adj (S.coe_adj_sub _ _ h))⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · refine Sym2.ind fun a b hmem => ?_
    change (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).chromaticNumber < G.chromaticNumber; rw [hχ]
    obtain ⟨f, hf⟩ := Je (iso.toHom.map_adj (show G.Adj a b from hmem))
    have hcol : (G.deleteEdges ({s(a, b)} : Set (Sym2 (Fin (m + m))))).Colorable 5 := ⟨Coloring.mk (fun x => f (iso x)) fun {u v} h => by
      obtain ⟨hA, hne⟩ := deleteEdges_adj.1 h
      exact hf _ _ (fun he => hne (Set.mem_singleton_iff.2 (Sym2.map.injective iso.injective he))) (iso.toHom.map_adj hA)⟩
    exact hcol.chromaticNumber_le.trans_lt (by decide)
  · have hlo : k + 4 ≤ G.minDegree := by
      rw [iso.minDegree_eq]; apply le_minDegree_of_forall_le_degree; intro x
      let nbr : Fin m ⊕ Unit → Fin m ⊕ Fin m
        | .inl v => match x with | .inl _ => .inr v | .inr _ => .inl v
        | .inr _ => match x with | .inl u => .inl (u + 1) | .inr u => .inr (u + 1)
      have hA z : (J m).Adj x (nbr z) := by cases x <;> cases z <;> first | trivial | exact (cycleGraph_adj (n := k + 1)).2 (Or.inr (by simp))
      have hI : Function.Injective nbr := fun u v h => by cases x <;> cases u <;> cases v <;> simp_all [nbr]
      rw [← card_neighborSet_eq_degree]
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, m] using Fintype.card_le_of_embedding
        (⟨fun z => ⟨nbr z, hA z⟩, fun _ _ h => hI (congrArg Subtype.val h)⟩ : (Fin m ⊕ Unit) ↪ (J m).neighborSet x)
    have hR : (k : ℝ) + 4 ≤ (G.minDegree : ℝ) := by exact_mod_cast hlo
    calc ((m + m : ℕ) : ℝ) / 2 = (k : ℝ) + 3 := by simp only [m, k, Nat.cast_add, Nat.cast_ofNat]; ring
      _ < (k : ℝ) + 4 := by linarith
      _ ≤ _ := hR

end
