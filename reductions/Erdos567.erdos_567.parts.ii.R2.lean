-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«567»

/-!
# Reduction `Erdos567.erdos_567.parts.ii.R2`

Target: `IsRamseySizeLinear Erdos567.K33`, i.e. `R(K_{3,3},H) ≤ C·e(H)` for every isolate-free
`H` (Erdős 567 / EFRS93; `e(H) = H.edgeSet.ncard`, the number of unordered edges).

This reduction splits the target into two strictly smaller statements:

* `H1` — the **finite** case `n ≤ 6`: the same assertion for host graphs `H` on at most six
  vertices.  Only finitely many shapes of `H` occur, and it is intended to be discharged by the
  Kővári–Sós–Turán double count together with Turán on the complement (a graph on `N ≥ 2000`
  vertices contains a `K_{3,3}` or six pairwise non-adjacent vertices, and six pairwise
  non-adjacent vertices carry every `H` on at most six vertices).
* `H2` — the **connected** case for `n > 6`: the same assertion restricted to *connected* `H`
  (the displayed `Finset` condition is connectedness: every nonempty proper vertex set is crossed
  by an edge).  This is the open core of EFRS93 for `K_{3,3}`, and it is strictly weaker than the
  target: a general isolate-free `H` is handled component by component.

`main` is **fully proved here** (no `sorry`): the colouring assertion with constant
`c = max C₁ C₂ 2` for all `n` and all isolate-free `H`, by strong induction on `n`
(`n ≤ 6` → `H1`; `n > 6` connected → `H2`; `n > 6` disconnected → split the vertex set at a
component boundary `S ⊔ Sᶜ` with no `H`-edge crossing, apply the induction hypothesis to the two
induced graphs reindexed to `Fin |S|` and `Fin |Sᶜ|`, whose edge counts satisfy
`e(H[S]) + e(H[Sᶜ]) ≤ e(H)` — only this inequality is formalized — and combine the two
complement-copies, whose images lie in the two halves
of the host).  The final step is the standard `graphRamsey`/`IsContained` unpacking used by the
merged `R1`/`R1.H1` files.

Credit: `ramsey_of_colouring` is a port of `proofs/Erdos567.erdos_567.parts.ii.R1.H1.lean`
(proved, sorry-free).  Mathlib + FormalConjectures only.
-/

open SimpleGraph Erdos567
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_ii_R2

def H1 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ), n ≤ 6 → ∀ (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * H.edgeSet.ncard)),
      (∃ a b : Fin 3 → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

def H2 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v, v ∉ S ∧ H.Adj u v) →
    ∀ C : SimpleGraph (Fin (C₀ * H.edgeSet.ncard)),
      (∃ a b : Fin 3 → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

/-- `Sym2.map` of an injective map is injective. -/
lemma sym2_map_inj {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sym2.eq_iff]; exact Or.inl ⟨hf h1, hf h2⟩
      · rw [Sym2.eq_iff]; exact Or.inr ⟨hf h1, hf h2⟩

/-- Transport a `K_{3,3}` along an injective adjacency-preserving map. -/
lemma lift_K33 {N M : ℕ} {C : SimpleGraph (Fin M)} {D : SimpleGraph (Fin N)}
    (f : Fin N → Fin M) (hf : Function.Injective f)
    (hAdj : ∀ u v, D.Adj u v ↔ C.Adj (f u) (f v))
    (h : ∃ a b : Fin 3 → Fin N,
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        ∀ i j, D.Adj (a i) (b j)) :
    ∃ a b : Fin 3 → Fin M,
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        ∀ i j, C.Adj (a i) (b j) := by
  obtain ⟨a, b, ha, hb, hab, hc⟩ := h
  exact ⟨f ∘ a, f ∘ b, hf.comp ha, hf.comp hb, fun i j hij => hab i j (hf hij),
    fun i j => (hAdj _ _).mp (hc i j)⟩

/-- Transport a copy of `H` in the complement along an injective adjacency-preserving map. -/
lemma lift_emb {N M n : ℕ} {C : SimpleGraph (Fin M)} {D : SimpleGraph (Fin N)}
    {H : SimpleGraph (Fin n)} (f : Fin N → Fin M) (hf : Function.Injective f)
    (hAdj : ∀ u v, D.Adj u v ↔ C.Adj (f u) (f v))
    (h : ∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ D.Adj (g u) (g v)) :
    ∃ g : Fin n → Fin M, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  obtain ⟨g, hg, hgc⟩ := h
  exact ⟨f ∘ g, hf.comp hg, fun u v huv hcon => hgc u v huv ((hAdj _ _).mpr hcon)⟩

/-- The standard unpacking: a colouring statement uniform in `n` and in the isolate-free `H`
bounds `graphRamsey K33 H` by `C₀ * e(H)`, i.e. gives `IsRamseySizeLinear K33`.
Port of `proofs/Erdos567.erdos_567.parts.ii.R1.H1.lean` (proved, sorry-free). -/
lemma ramsey_of_colouring
    (hram : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₀ * H.edgeSet.ncard)),
        (∃ a b : Fin 3 → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) :
    type_of% @Erdos567.erdos_567.parts.ii := by
  obtain ⟨C₀, hC₀, hram⟩ := hram
  refine ⟨(C₀ : ℝ), by exact_mod_cast (show 0 < C₀ by omega), ?_⟩
  intro n H inst hdeg
  have hnoiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
  clear hdeg inst
  have hle_nat : graphRamsey K33 H ≤ C₀ * H.edgeSet.ncard := by
    apply Nat.sInf_le
    intro C
    have hramC := hram n H hnoiso
    rcases hramC C with ⟨a, b, ha, hb, hdisj, hadj⟩ | ⟨g, hg, hnot⟩
    · left
      refine ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j
        · simp [K33, completeBipartiteGraph] at hxy
        · exact hadj i j
        · exact (hadj j i).symm
        · simp [K33, completeBipartiteGraph] at hxy
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j
        · exact congrArg Sum.inl (ha hxy)
        · exact (hdisj i j hxy).elim
        · exact (hdisj j i hxy.symm).elim
        · exact congrArg Sum.inr (hb hxy)
    · right
      refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
      intro u v huv
      exact ⟨fun h => huv.ne (hg h), hnot u v huv⟩
  exact_mod_cast hle_nat

lemma all_colouring (C₁ C₂ : ℕ) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hFin : ∀ (n : ℕ), n ≤ 6 → ∀ (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (C₁ * H.edgeSet.ncard)),
      (∃ a b : Fin 3 → Fin (C₁ * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₁ * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)))
    (hConn : ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∃ u ∈ S, ∃ v, v ∉ S ∧ H.Adj u v) →
      ∀ C : SimpleGraph (Fin (C₂ * H.edgeSet.ncard)),
      (∃ a b : Fin 3 → Fin (C₂ * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₂ * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      ∀ C : SimpleGraph (Fin (max (max C₁ C₂) 2 * H.edgeSet.ncard)),
      (∃ a b : Fin 3 → Fin (max (max C₁ C₂) 2 * H.edgeSet.ncard),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (max (max C₁ C₂) 2 * H.edgeSet.ncard),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)) := by
  classical
  have hc1 : C₁ ≤ max (max C₁ C₂) 2 := by omega
  have hc2 : C₂ ≤ max (max C₁ C₂) 2 := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hIF C
  by_cases hsmall : n ≤ 6
  · have hle : C₁ * H.edgeSet.ncard ≤ max (max C₁ C₂) 2 * H.edgeSet.ncard := Nat.mul_le_mul_right _ hc1
    rcases hFin n hsmall H hIF (C.comap (Fin.castLE hle)) with h | h
    · exact Or.inl (lift_K33 (Fin.castLE hle) (Fin.castLE_injective hle) (fun _ _ => Iff.rfl) h)
    · exact Or.inr (lift_emb (Fin.castLE hle) (Fin.castLE_injective hle) (fun _ _ => Iff.rfl) h)
  · have hn6 : 6 < n := by omega
    by_cases hconn : (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∃ u ∈ S, ∃ v, v ∉ S ∧ H.Adj u v)
    · have hle : C₂ * H.edgeSet.ncard ≤ max (max C₁ C₂) 2 * H.edgeSet.ncard := Nat.mul_le_mul_right _ hc2
      rcases hConn n hn6 H hIF hconn (C.comap (Fin.castLE hle)) with h | h
      · exact Or.inl (lift_K33 (Fin.castLE hle) (Fin.castLE_injective hle) (fun _ _ => Iff.rfl) h)
      · exact Or.inr (lift_emb (Fin.castLE hle) (Fin.castLE_injective hle) (fun _ _ => Iff.rfl) h)
    · push_neg at hconn
      obtain ⟨S, hSne, hSprop, hcross0⟩ := hconn
      have hcross : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S := by
        intro u hu v huv
        by_contra hv
        exact hcross0 u hu v hv huv
      set T : Finset (Fin n) := Sᶜ with hTdef
      have hTmem : ∀ v : Fin n, v ∈ T ↔ v ∉ S := by
        intro v; rw [hTdef, Finset.mem_compl]
      have hSlt : S.card < n := by
        have hss : S ⊂ (Finset.univ : Finset (Fin n)) := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.subset_univ S, hSprop⟩
        simpa using Finset.card_lt_card hss
      have hTlt : T.card < n := by
        have hc : T.card = n - S.card := by rw [hTdef, Finset.card_compl, Fintype.card_fin]
        have : 0 < S.card := Finset.card_pos.mpr hSne
        omega
      set φS : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S) with hφS
      set φT : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T) with hφT
      set SG : SimpleGraph ↥S := H.induce (↑S : Set (Fin n)) with hSG
      set TG : SimpleGraph ↥T := H.induce (↑T : Set (Fin n)) with hTG
      set HS : SimpleGraph (Fin S.card) := SG.map φS.toEmbedding with hHS
      set HT : SimpleGraph (Fin T.card) := TG.map φT.toEmbedding with hHT
      have hifS : (∀ v : Fin S.card, ∃ w : Fin S.card, HS.Adj v w) := by
        intro i
        obtain ⟨w, hw⟩ := hIF (φS.symm i).1
        have hwS : w ∈ S := hcross (φS.symm i).1 (φS.symm i).2 w hw
        refine ⟨φS ⟨w, hwS⟩, ?_⟩
        rw [hHS]
        refine (SimpleGraph.map_adj φS.toEmbedding SG _ _).mpr ⟨φS.symm i, ⟨w, hwS⟩, ?_, ?_, ?_⟩
        · rw [hSG, SimpleGraph.induce_adj]; exact hw
        · simp
        · simp
      have hifT : (∀ v : Fin T.card, ∃ w : Fin T.card, HT.Adj v w) := by
        intro i
        obtain ⟨w, hw⟩ := hIF (φT.symm i).1
        have hmemT : (φT.symm i).1 ∈ T := (φT.symm i).2
        have hmem_negS : ¬ ((φT.symm i).1 ∈ S) := (hTmem _).mp hmemT
        have hwT : w ∈ T := by
          by_contra hw'
          have hwS : w ∈ S := by
            by_contra h
            exact hw' ((hTmem w).mpr h)
          exact hmem_negS (hcross w hwS _ (H.adj_symm hw))
        refine ⟨φT ⟨w, hwT⟩, ?_⟩
        rw [hHT]
        refine (SimpleGraph.map_adj φT.toEmbedding TG _ _).mpr ⟨φT.symm i, ⟨w, hwT⟩, ?_, ?_, ?_⟩
        · rw [hTG, SimpleGraph.induce_adj]; exact hw
        · simp
        · simp
      have hSGn : HS.edgeSet.ncard = SG.edgeSet.ncard := by
        have him : (φS.toEmbedding.sym2Map '' SG.edgeSet).ncard = SG.edgeSet.ncard :=
          Set.ncard_image_of_injective _ (sym2_map_inj (⇑φS) (fun a b h => φS.injective h))
        rw [show HS = SimpleGraph.map (⇑φS.toEmbedding) SG from hHS, SimpleGraph.edgeSet_map, him]
      have hTGn : HT.edgeSet.ncard = TG.edgeSet.ncard := by
        have him : (φT.toEmbedding.sym2Map '' TG.edgeSet).ncard = TG.edgeSet.ncard :=
          Set.ncard_image_of_injective _ (sym2_map_inj (⇑φT) (fun a b h => φT.injective h))
        rw [show HT = SimpleGraph.map (⇑φT.toEmbedding) TG from hHT, SimpleGraph.edgeSet_map, him]
      have heS : HS.edgeSet.ncard = SG.edgeFinset.card := by
        rw [hSGn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      have heT : HT.edgeSet.ncard = TG.edgeFinset.card := by
        rw [hTGn, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      have hM1info : ∀ e ∈ SG.edgeFinset.image (Sym2.map (fun v : ↥S => (v : Fin n))),
          ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ H.Adj a b ∧ e = s(a, b) := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        induction x using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hSG, SimpleGraph.induce_adj] at hx
          exact ⟨u.1, v.1, u.2, v.2, hx, by rw [Sym2.map_mk]⟩
      have hM2info : ∀ e ∈ TG.edgeFinset.image (Sym2.map (fun v : ↥T => (v : Fin n))),
          ∃ a b : Fin n, a ∈ T ∧ b ∈ T ∧ H.Adj a b ∧ e = s(a, b) := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        induction x using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hTG, SimpleGraph.induce_adj] at hx
          exact ⟨u.1, v.1, u.2, v.2, hx, by rw [Sym2.map_mk]⟩
      have hsum : HS.edgeSet.ncard + HT.edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [heS, heT]
        have hfin : H.edgeSet.ncard = H.edgeFinset.card := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
        rw [hfin]
        have hM1sub : SG.edgeFinset.image (Sym2.map (fun v : ↥S => (v : Fin n))) ⊆ H.edgeFinset := by
          intro e he
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hM1info e he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simpa using hab
        have hM2sub : TG.edgeFinset.image (Sym2.map (fun v : ↥T => (v : Fin n))) ⊆ H.edgeFinset := by
          intro e he
          obtain ⟨a, b, ha, hb, hab, rfl⟩ := hM2info e he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simpa using hab
        have hdisj : Disjoint (SG.edgeFinset.image (Sym2.map (fun v : ↥S => (v : Fin n))))
            (TG.edgeFinset.image (Sym2.map (fun v : ↥T => (v : Fin n)))) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨a, b, ha, hb, hab, he1eq⟩ := hM1info e he1
          obtain ⟨a', b', ha', hb', hab', he2eq⟩ := hM2info e he2
          have heq : s(a, b) = s(a', b') := by rw [← he1eq, he2eq]
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : a ∈ T := by rw [h1]; exact ha'
            exact (hTmem a).mp this ha
          · have : a ∈ T := by rw [h1]; exact hb'
            exact (hTmem a).mp this ha
        calc SG.edgeFinset.card + TG.edgeFinset.card
            = (SG.edgeFinset.image (Sym2.map (fun v : ↥S => (v : Fin n))) ∪
                TG.edgeFinset.image (Sym2.map (fun v : ↥T => (v : Fin n)))).card := by
              rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (sym2_map_inj _ (fun a b h => Subtype.ext h)),
                Finset.card_image_of_injective _ (sym2_map_inj _ (fun a b h => Subtype.ext h))]
          _ ≤ H.edgeFinset.card := Finset.card_le_card (Finset.union_subset hM1sub hM2sub)
      -- apply the induction hypothesis to the two parts
      have hNsum : max (max C₁ C₂) 2 * HS.edgeSet.ncard + max (max C₁ C₂) 2 * HT.edgeSet.ncard
          ≤ max (max C₁ C₂) 2 * H.edgeSet.ncard := by
        have h1 : max (max C₁ C₂) 2 * (HS.edgeSet.ncard + HT.edgeSet.ncard)
            ≤ max (max C₁ C₂) 2 * H.edgeSet.ncard := Nat.mul_le_mul_left _ hsum
        rw [Nat.mul_add] at h1
        exact h1
      let fS : Fin (max (max C₁ C₂) 2 * HS.edgeSet.ncard) → Fin (max (max C₁ C₂) 2 * H.edgeSet.ncard) :=
        Fin.castLE (by omega)
      let fT : Fin (max (max C₁ C₂) 2 * HT.edgeSet.ncard) → Fin (max (max C₁ C₂) 2 * H.edgeSet.ncard) :=
        fun i => ⟨i.val + max (max C₁ C₂) 2 * HS.edgeSet.ncard, by omega⟩
      have hinjT : Function.Injective fT := by
        intro a b hab
        have : a.val + max (max C₁ C₂) 2 * HS.edgeSet.ncard
            = b.val + max (max C₁ C₂) 2 * HS.edgeSet.ncard := congrArg Fin.val hab
        exact Fin.ext (by omega)
      rcases ih S.card hSlt HS hifS (C.comap fS) with hS1 | hS2
      · exact Or.inl (lift_K33 fS (Fin.castLE_injective _) (fun _ _ => Iff.rfl) hS1)
      rcases ih T.card hTlt HT hifT (C.comap fT) with hT1 | hT2
      · exact Or.inl (lift_K33 fT hinjT (fun _ _ => Iff.rfl) hT1)
      obtain ⟨gS, hgSinj, hgSadj⟩ := hS2
      obtain ⟨gT, hgTinj, hgTadj⟩ := hT2
      refine Or.inr ⟨fun v => if hv : v ∈ S then fS (gS (φS ⟨v, hv⟩))
        else fT (gT (φT ⟨v, (hTmem v).mpr hv⟩)), ?_, ?_⟩
      · -- injective
        intro u v huv
        by_cases hu : u ∈ S
        · by_cases hv : v ∈ S
          · simp only [dif_pos hu, dif_pos hv] at huv
            exact congrArg Subtype.val (φS.injective (hgSinj (Fin.castLE_injective _ huv)))
          · simp only [dif_pos hu, dif_neg hv] at huv
            have h1 : (gS (φS ⟨u, hu⟩)).val < max (max C₁ C₂) 2 * HS.edgeSet.ncard := (gS _).isLt
            have h2 : (fS (gS (φS ⟨u, hu⟩))).val = (gS (φS ⟨u, hu⟩)).val := by simp [fS]
            have h3 : (fT (gT (φT ⟨v, (hTmem v).mpr hv⟩))).val
                = (gT (φT ⟨v, (hTmem v).mpr hv⟩)).val
                  + max (max C₁ C₂) 2 * HS.edgeSet.ncard := by simp [fT]
            have h4 := congrArg Fin.val huv
            omega
        · by_cases hv : v ∈ S
          · simp only [dif_neg hu, dif_pos hv] at huv
            have h1 : (gS (φS ⟨v, hv⟩)).val < max (max C₁ C₂) 2 * HS.edgeSet.ncard := (gS _).isLt
            have h2 : (fS (gS (φS ⟨v, hv⟩))).val = (gS (φS ⟨v, hv⟩)).val := by simp [fS]
            have h3 : (fT (gT (φT ⟨u, (hTmem u).mpr hu⟩))).val
                = (gT (φT ⟨u, (hTmem u).mpr hu⟩)).val
                  + max (max C₁ C₂) 2 * HS.edgeSet.ncard := by simp [fT]
            have h4 := congrArg Fin.val huv
            omega
          · simp only [dif_neg hu, dif_neg hv] at huv
            exact congrArg Subtype.val (φT.injective (hgTinj (Fin.ext (by
              have h := congrArg Fin.val huv
              simp only [fT, Fin.val_mk] at h
              exact Nat.add_right_cancel h))))
      · -- edges of H land on non-edges of C
        intro u v huv
        have hmemS : u ∈ S ↔ v ∈ S := by
          constructor
          · intro hu; exact hcross u hu v huv
          · intro hv
            by_contra hu
            exact hu (hcross v hv u (H.adj_symm huv))
        by_cases hu : u ∈ S
        · have hv : v ∈ S := hmemS.mp hu
          simp only [dif_pos hu, dif_pos hv]
          refine hgSadj (φS ⟨u, hu⟩) (φS ⟨v, hv⟩) ?_
          rw [hHS, SimpleGraph.map_adj]
          exact ⟨⟨u, hu⟩, ⟨v, hv⟩, by rw [hSG, SimpleGraph.induce_adj]; exact huv, rfl, rfl⟩
        · have hv : v ∉ S := by
            intro hv; exact hu (hmemS.mpr hv)
          simp only [dif_neg hu, dif_neg hv]
          refine hgTadj (φT ⟨u, (hTmem u).mpr hu⟩) (φT ⟨v, (hTmem v).mpr hv⟩) ?_
          rw [hHT, SimpleGraph.map_adj]
          exact ⟨⟨u, (hTmem u).mpr hu⟩, ⟨v, (hTmem v).mpr hv⟩,
            by rw [hTG, SimpleGraph.induce_adj]; exact huv, rfl, rfl⟩


theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.ii := by
  rintro ⟨C₁, hC₁, hFin⟩ ⟨C₂, hC₂, hConn⟩
  exact ramsey_of_colouring
    ⟨max (max C₁ C₂) 2, by omega, all_colouring C₁ C₂ hC₁ hC₂ hFin hConn⟩

end OMA.R_Erdos567_erdos_567_parts_ii_R2
