import OMAReductions.R_arxiv_2502_10147_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Reduction of `arxiv-2502.10147.R1.H2`: Connected, Regular Brooks Boundary and Sub-Brooks Core

Credit: @emirhanbakir (Kempe-step lifting lemmas adapted from @bigdegenenergy's R1.H1 proof)

We reduce `arxiv-2502.10147.R1.H2` (the `k ≤ Δ(G)` regime of Conjecture 2 of arXiv:2502.10147)
to two sharp hypotheses on connected graphs:

* `H1` (Brooks / Feghali-Johnson-Paulusma boundary, known theorem): Every connected `Δ`-regular
  finite simple graph `G` with `4 ≤ Δ` and `ω(G) + 2 ≤ Δ` is `Δ`-Kempe-recolourable.
* `H2` (strictly sub-Brooks open core): Every connected finite simple graph `G` with
  `7 ≤ Δ(G)`, `ω(G) + 5 ≤ Δ(G)`, `6 ≤ k < Δ(G)`, and `ω(G) + 2 * (Δ(G) + 1) ≤ 3 * k`
  is `k`-Kempe-recolourable.

Unconditionally proved in this reduction:
1. Connected-component decomposition of Kempe-recolourability.
2. A degeneracy-based Kempe-recolourability theorem (`recolorable_of_every_reachable_has_low_deg`):
   if `G.maxDegree ≤ k` and every vertex can reach a vertex of degree `< k`, then `G` is
   `k`-Kempe-recolourable. This simultaneously resolves all components with `Δ(C) < k`
   (Las Vergnas-Meyniel) and all connected non-`Δ`-regular graphs with `k = Δ`.
3. Arithmetic elimination of `Δ ∈ {4, 5, 6}` and `k ≤ 5` in the strictly sub-Brooks case `k < Δ`.
-/

namespace OMA.R_arxiv_2502_10147_R1_H2_R1

open OMA.S_arxiv_2502_10147

/-- Brooks / Feghali-Johnson-Paulusma boundary: connected `Δ`-regular graphs with `Δ ≥ 4`
and `ω(G) + 2 ≤ Δ` are `Δ`-Kempe-recolourable. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.Connected → (∀ v : Fin n, G.degree v = G.maxDegree) →
      4 ≤ G.maxDegree → G.cliqueNum + 2 ≤ G.maxDegree →
        OMA.S_arxiv_2502_10147.IsRecolorable G G.maxDegree

/-- Strictly sub-Brooks open core of Conjecture 2 (`ε = 1/3`): connected graphs with
`Δ ≥ 7`, `ω + 5 ≤ Δ`, `6 ≤ k < Δ`, and `ω + 2 * (Δ + 1) ≤ 3 * k`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.Connected → 7 ≤ G.maxDegree → G.cliqueNum + 5 ≤ G.maxDegree →
      6 ≤ k → k < G.maxDegree →
        G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k →
          OMA.S_arxiv_2502_10147.IsRecolorable G k

lemma exists_kempeStep {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (root : {v : Fin n | c v = a ∨ c v = b}) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧
      (∀ v : Fin n,
        let onComp := ∃ hv : v ∈ {w | c w = a ∨ c w = b},
          (G.induce {w | c w = a ∨ c w = b}).Reachable root ⟨v, hv⟩
        (onComp → c' v = Equiv.swap a b (c v)) ∧
        (¬ onComp → c' v = c v)) := by
  classical
  let allowed : Set (Fin n) := {w | c w = a ∨ c w = b}
  let onComp (v : Fin n) : Prop :=
    ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
  let f : Fin n → Fin k := fun v => if onComp v then Equiv.swap a b (c v) else c v
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv hEq
    dsimp only [f] at hEq
    by_cases hu : onComp u <;> by_cases hv : onComp v
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv ((Equiv.swap a b).injective hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hu with ⟨hu_mem, hu_reach⟩
      have hcu : c u = a ∨ c u = b := hu_mem
      have hcv_mem : v ∈ allowed := by
        rcases hcu with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq.symm
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq.symm
      apply hv
      refine ⟨hcv_mem, hu_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hv with ⟨hv_mem, hv_reach⟩
      have hcv : c v = a ∨ c v = b := hv_mem
      have hcu_mem : u ∈ allowed := by
        rcases hcv with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq
      apply hu
      refine ⟨hcu_mem, hv_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv.symm
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv hEq
  let c' : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
  refine ⟨c', ⟨a, b, hab, root, ?_⟩, ?_⟩
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]

lemma exists_kempeStep_singleton {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (v : Fin n) (b : Fin k) (hb : c v ≠ b)
    (hno : ∀ u : Fin n, G.Adj v u → c u ≠ b) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧ c' v = b ∧ ∀ u : Fin n, u ≠ v → c' u = c u := by
  let a := c v
  have hroot : v ∈ {w : Fin n | c w = a ∨ c w = b} := Or.inl rfl
  rcases exists_kempeStep G c a b hb ⟨v, hroot⟩ with ⟨c', hkempe, hspec⟩
  have hreach_eq : ∀ {w : Fin n} (hw : w ∈ {u : Fin n | c u = a ∨ c u = b}),
      (G.induce {u : Fin n | c u = a ∨ c u = b}).Reachable ⟨v, hroot⟩ ⟨w, hw⟩ → w = v := by
    intro w hw hreach
    rcases hreach with ⟨walk⟩
    cases walk with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exfalso
      have hadjG : G.Adj v z.1 := hadj
      rcases z.2 with hza | hzb
      · exact c.valid hadjG hza.symm
      · exact hno z.1 hadjG hzb
  refine ⟨c', hkempe, ?_, ?_⟩
  · have hv_comp : ∃ hv : v ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨v, hv⟩ :=
      ⟨hroot, SimpleGraph.Reachable.refl _⟩
    rw [(hspec v).1 hv_comp]
    exact Equiv.swap_apply_left a b
  · intro u hu
    have hu_not : ¬ ∃ hv : u ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨u, hv⟩ := by
      rintro ⟨hu_mem, hreach⟩
      exact hu (hreach_eq hu_mem hreach)
    exact (hspec u).2 hu_not

lemma exists_walk_avoiding_deg_le_one {W : Type*} (H : SimpleGraph W) (v : W)
    (hdeg : ∀ x y : W, H.Adj v x → H.Adj v y → x = y) :
    ∀ (m : ℕ) {u w : W} (p : H.Walk u w), p.length ≤ m → u ≠ v → w ≠ v →
      ∃ q : H.Walk u w, v ∉ q.support := by
  intro m
  induction m with
  | zero =>
    intro u w p hp hu _
    cases p with
    | nil => exact ⟨.nil, by simp [hu.symm]⟩
    | cons _ _ => simp at hp
  | succ m ih =>
    intro u w p hp hu hw
    cases p with
    | nil => exact ⟨.nil, by simp [hu.symm]⟩
    | @cons _ z _ hadj p' =>
      by_cases hzv : z = v
      · subst hzv
        cases p' with
        | nil => exact absurd rfl hw
        | @cons _ z' _ hadj' p'' =>
          have huz' : u = z' := hdeg u z' hadj.symm hadj'
          subst huz'
          have hlen : p''.length ≤ m := by
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          exact ih p'' hlen hu hw
      · have hlen : p'.length ≤ m := by
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        rcases ih p' hlen hzv hw with ⟨q', hq'⟩
        exact ⟨.cons hadj q', by simp [hu.symm, hq']⟩

lemma walk_comap_of_avoiding_last {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (allowed : Set (Fin (n + 1))) (allowed' : Set (Fin n))
    (hsub : ∀ i : Fin n, i.castSucc ∈ allowed ↔ i ∈ allowed')
    {u w : allowed} (q : (G.induce allowed).Walk u w)
    (havoid : ∀ x ∈ q.support, x.1 ≠ Fin.last n) :
    ∀ {i j : Fin n} (hi : i ∈ allowed') (hj : j ∈ allowed'),
      u.1 = i.castSucc → w.1 = j.castSucc →
      ((G.comap Fin.castSucc).induce allowed').Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction q with
  | nil =>
    intro i j hi hj hu hw
    have hij : i = j := Fin.castSucc_injective n (hu.symm.trans hw)
    subst hij
    exact SimpleGraph.Reachable.refl _
  | @cons u x w hadj q' ih =>
    intro i j hi hj hu hw
    have hx_ne : x.1 ≠ Fin.last n := havoid x (by simp)
    rcases Fin.exists_castSucc_eq.mpr hx_ne with ⟨k, hk⟩
    have hk_mem : k ∈ allowed' := (hsub k).mp (hk ▸ x.2)
    have hadj' : ((G.comap Fin.castSucc).induce allowed').Adj ⟨i, hi⟩ ⟨k, hk_mem⟩ := by
      change G.Adj i.castSucc k.castSucc
      rw [← hu, hk]
      exact hadj
    have hreach' : ((G.comap Fin.castSucc).induce allowed').Reachable ⟨k, hk_mem⟩ ⟨j, hj⟩ :=
      ih (fun y hy => havoid y (by simp [hy])) hk_mem hj hk.symm hw
    exact (SimpleGraph.Adj.reachable hadj').trans hreach'

/-- Lifting a Kempe step on `G - last` to at most two Kempe steps on `G`, requiring only
that the deleted vertex `Fin.last n` has degree strictly less than `k`. -/
lemma lift_kempeStep_of_deg_lt {n k : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (hdeg : G.degree (Fin.last n) < k)
    (c₁ : G.Coloring (Fin k))
    (c₁' c₂' : (G.comap Fin.castSucc).Coloring (Fin k))
    (hrest : ∀ i : Fin n, c₁ i.castSucc = c₁' i)
    (hkempe : IsKempeChange (G.comap Fin.castSucc) c₁' c₂') :
    ∃ c₂ : G.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G) c₁ c₂ ∧
      ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
  let G' := G.comap Fin.castSucc
  rcases hkempe with ⟨a, b, hab, root', hspec'⟩
  let allowed' : Set (Fin n) := {i | c₁' i = a ∨ c₁' i = b}
  let v := Fin.last n
  have lift_direct : ∀ (c : G.Coloring (Fin k)),
      (∀ i : Fin n, c i.castSucc = c₁' i) →
      (∀ x y : {w : Fin (n + 1) | c w = a ∨ c w = b},
        ∀ hv : v ∈ {w : Fin (n + 1) | c w = a ∨ c w = b},
          (G.induce {w : Fin (n + 1) | c w = a ∨ c w = b}).Adj ⟨v, hv⟩ x →
          (G.induce {w : Fin (n + 1) | c w = a ∨ c w = b}).Adj ⟨v, hv⟩ y → x = y) →
      ∃ c₂ : G.Coloring (Fin k),
        IsKempeChange G c c₂ ∧ ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
    intro c hc_rest hdeg_v
    let allowed : Set (Fin (n + 1)) := {w | c w = a ∨ c w = b}
    have hsub : ∀ i : Fin n, i.castSucc ∈ allowed ↔ i ∈ allowed' := by
      intro i
      simp only [allowed, allowed', Set.mem_ofPred_eq, hc_rest i]
    have hroot_mem : root'.1.castSucc ∈ allowed := (hsub root'.1).mpr root'.2
    rcases exists_kempeStep G c a b hab ⟨root'.1.castSucc, hroot_mem⟩ with ⟨c₂, hstep, hspec⟩
    refine ⟨c₂, hstep, ?_⟩
    intro i
    have hi_iff : (∃ hi : i.castSucc ∈ allowed,
        (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩) ↔
        (∃ hi' : i ∈ allowed', (G'.induce allowed').Reachable root' ⟨i, hi'⟩) := by
      constructor
      · rintro ⟨hi, hreach⟩
        have hi' : i ∈ allowed' := (hsub i).mp hi
        refine ⟨hi', ?_⟩
        by_cases hv_mem : v ∈ allowed
        · rcases hreach with ⟨p⟩
          have hne_root : root'.1.castSucc ≠ v := Fin.castSucc_ne_last root'.1
          have hne_i : i.castSucc ≠ v := Fin.castSucc_ne_last i
          have hdeg_ind : ∀ x y : allowed,
              (G.induce allowed).Adj ⟨v, hv_mem⟩ x →
              (G.induce allowed).Adj ⟨v, hv_mem⟩ y → x = y :=
            fun x y hx hy => hdeg_v x y hv_mem hx hy
          rcases exists_walk_avoiding_deg_le_one (G.induce allowed) ⟨v, hv_mem⟩ hdeg_ind
            p.length p le_rfl (fun h => hne_root (congrArg Subtype.val h))
            (fun h => hne_i (congrArg Subtype.val h)) with ⟨q, hq⟩
          have hq_avoid : ∀ x ∈ q.support, x.1 ≠ v := by
            intro x hx hxv
            apply hq
            have : x = ⟨v, hv_mem⟩ := Subtype.ext hxv
            rwa [← this]
          exact walk_comap_of_avoiding_last G allowed allowed' hsub q hq_avoid
            root'.2 hi' rfl rfl
        · rcases hreach with ⟨p⟩
          have hq_avoid : ∀ x ∈ p.support, x.1 ≠ v := by
            intro x _ hxv
            exact hv_mem (hxv ▸ x.2)
          exact walk_comap_of_avoiding_last G allowed allowed' hsub p hq_avoid
            root'.2 hi' rfl rfl
      · rintro ⟨hi', hreach'⟩
        refine ⟨(hsub i).mpr hi', ?_⟩
        rcases hreach' with ⟨p⟩
        let f : G'.induce allowed' →g G.induce allowed :=
          { toFun := fun x => ⟨x.1.castSucc, (hsub x.1).mpr x.2⟩
            map_rel' := fun hadj => hadj }
        exact ⟨p.map f⟩
    by_cases hcomp : ∃ hi' : i ∈ allowed', (G'.induce allowed').Reachable root' ⟨i, hi'⟩
    · have hcompG : ∃ hi : i.castSucc ∈ allowed,
          (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩ :=
        hi_iff.mpr hcomp
      rw [(hspec i.castSucc).1 hcompG, (hspec' i).1 hcomp, hc_rest i]
    · have hcompG : ¬ ∃ hi : i.castSucc ∈ allowed,
          (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩ := by
        intro h
        exact hcomp (hi_iff.mp h)
      rw [(hspec i.castSucc).2 hcompG, (hspec' i).2 hcomp, hc_rest i]
  by_cases hcv : c₁ v = a ∨ c₁ v = b
  · by_cases hex : ∃ d : Fin k, d ≠ a ∧ d ≠ b ∧ ∀ u : Fin (n + 1), G.Adj v u → c₁ u ≠ d
    · rcases hex with ⟨d, hda, hdb, hno⟩
      have hne_d : c₁ v ≠ d := by
        rcases hcv with h | h
        · exact h ▸ hda.symm
        · exact h ▸ hdb.symm
      rcases exists_kempeStep_singleton G c₁ v d hne_d hno with ⟨cmid, hstep1, hcv_mid, hrest_mid⟩
      have hmid_rest : ∀ i : Fin n, cmid i.castSucc = c₁' i := by
        intro i
        rw [hrest_mid i.castSucc (Fin.castSucc_ne_last i), hrest i]
      have hnot_mem : v ∉ {w : Fin (n + 1) | cmid w = a ∨ cmid w = b} := by
        simp only [Set.mem_ofPred_eq, hcv_mid]
        exact not_or.mpr ⟨hda, hdb⟩
      rcases lift_direct cmid hmid_rest (fun _ _ hv => absurd hv hnot_mem) with
        ⟨c₂, hstep2, hc₂_rest⟩
      exact ⟨c₂, Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2), hc₂_rest⟩
    · push Not at hex
      have hdeg_v : ∀ x y : {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b},
          ∀ hv : v ∈ {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b},
            (G.induce {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b}).Adj ⟨v, hv⟩ x →
            (G.induce {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b}).Adj ⟨v, hv⟩ y → x = y := by
        intro x y _ hx_adj hy_adj
        by_contra hxy
        have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hxG : G.Adj v x.1 := hx_adj
        have hyG : G.Adj v y.1 := hy_adj
        have hcol : ∃ col_other : Fin k, col_other ≠ c₁ v ∧ c₁ x.1 = col_other ∧ c₁ y.1 = col_other := by
          rcases hcv with hv_a | hv_b
          · refine ⟨b, ?_, ?_, ?_⟩
            · rw [hv_a]; exact hab.symm
            · rcases x.2 with h | h
              · exact absurd (hv_a.trans h.symm) (c₁.valid hxG)
              · exact h
            · rcases y.2 with h | h
              · exact absurd (hv_a.trans h.symm) (c₁.valid hyG)
              · exact h
          · refine ⟨a, ?_, ?_, ?_⟩
            · rw [hv_b]; exact hab
            · rcases x.2 with h | h
              · exact h
              · exact absurd (hv_b.trans h.symm) (c₁.valid hxG)
            · rcases y.2 with h | h
              · exact h
              · exact absurd (hv_b.trans h.symm) (c₁.valid hyG)
        rcases hcol with ⟨col_other, hother_ne, hcx, hcy⟩
        let S := G.neighborFinset v
        let S' := S.erase x.1
        have hxS : x.1 ∈ S := (G.mem_neighborFinset v x.1).mpr hxG
        have hyS' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨hxy_val.symm, (G.mem_neighborFinset v y.1).mpr hyG⟩
        have himg : Finset.univ.erase (c₁ v) ⊆ S'.image c₁ := by
          intro d hd
          rcases Finset.mem_erase.mp hd with ⟨hd_ne_v, _⟩
          by_cases hd_other : d = col_other
          · exact Finset.mem_image.mpr ⟨y.1, hyS', hcy.trans hd_other.symm⟩
          · have hda : d ≠ a := by
              rcases hcv with hv_a | hv_b
              · exact hv_a ▸ hd_ne_v
              · exact fun h => hd_other (by
                  rcases x.2 with hxa | hxb
                  · exact h.trans (hxa.symm.trans hcx)
                  · exact absurd (hv_b.trans hxb.symm) (c₁.valid hxG))
            have hdb : d ≠ b := by
              rcases hcv with hv_a | hv_b
              · exact fun h => hd_other (by
                  rcases x.2 with hxa | hxb
                  · exact absurd (hv_a.trans hxa.symm) (c₁.valid hxG)
                  · exact h.trans (hxb.symm.trans hcx))
              · exact hv_b ▸ hd_ne_v
            rcases hex d hda hdb with ⟨u, huG, hcu⟩
            have hu_ne_x : u ≠ x.1 := fun h => hd_other (hcu.symm.trans (h ▸ hcx))
            have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu_ne_x, (G.mem_neighborFinset v u).mpr huG⟩
            exact Finset.mem_image.mpr ⟨u, huS', hcu⟩
        have hcard1 : (Finset.univ.erase (c₁ v)).card ≤ S'.card :=
          (Finset.card_le_card himg).trans Finset.card_image_le
        have hcard2 : (Finset.univ.erase (c₁ v)).card + 1 = k := by
          rw [Finset.card_erase_add_one (Finset.mem_univ (c₁ v)), Finset.card_fin]
        have hcard3 : S'.card + 1 = G.degree v := by
          rw [Finset.card_erase_add_one hxS, G.card_neighborFinset_eq_degree v]
        have hdegv : G.degree v < k := hdeg
        omega
      rcases lift_direct c₁ hrest hdeg_v with ⟨c₂, hstep, hc₂_rest⟩
      exact ⟨c₂, Relation.ReflTransGen.single hstep, hc₂_rest⟩
  · rcases lift_direct c₁ hrest (fun _ _ hv => absurd hv hcv) with ⟨c₂, hstep, hc₂_rest⟩
    exact ⟨c₂, Relation.ReflTransGen.single hstep, hc₂_rest⟩

lemma isRecolorable_of_erase_last_deg_lt {n k : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (hdeg : G.degree (Fin.last n) < k)
    (hrecol' : IsRecolorable (G.comap Fin.castSucc) k) :
    IsRecolorable G k := by
  intro source target
  let G' : SimpleGraph (Fin n) := G.comap Fin.castSucc
  let hom : G' →g G := ⟨Fin.castSucc, fun h => h⟩
  let source' : G'.Coloring (Fin k) := source.comp hom
  let target' : G'.Coloring (Fin k) := target.comp hom
  have hseq' : Relation.ReflTransGen (IsKempeChange G') source' target' := hrecol' source' target'
  have hlift : ∀ (c₂' : G'.Coloring (Fin k)),
      Relation.ReflTransGen (IsKempeChange G') source' c₂' →
      ∃ c₂ : G.Coloring (Fin k),
        Relation.ReflTransGen (IsKempeChange G) source c₂ ∧
        ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
    intro c₂' hwalk
    induction hwalk with
    | refl => exact ⟨source, Relation.ReflTransGen.refl, fun _ => rfl⟩
    | @tail c_mid' c_end' _ hstep ih_walk =>
      rcases ih_walk with ⟨c_mid, hreach_mid, hrest_mid⟩
      rcases lift_kempeStep_of_deg_lt G hdeg c_mid c_mid' c_end' hrest_mid hstep with
        ⟨c_end, hreach_step, hrest_end⟩
      exact ⟨c_end, hreach_mid.trans hreach_step, hrest_end⟩
  rcases hlift target' hseq' with ⟨c_final, hreach_final, hrest_final⟩
  let v := Fin.last n
  by_cases hv : c_final v = target v
  · have hEq : c_final = target := by
      ext u
      by_cases hu : u = v
      · rw [hu, hv]
      · rcases Fin.exists_castSucc_eq.mpr hu with ⟨i, rfl⟩
        exact congrArg Fin.val (hrest_final i)
    rwa [← hEq]
  · have hno : ∀ u : Fin (n + 1), G.Adj v u → c_final u ≠ target v := by
      intro u huG
      have hu_ne : u ≠ v := (G.ne_of_adj huG).symm
      rcases Fin.exists_castSucc_eq.mpr hu_ne with ⟨i, rfl⟩
      rw [hrest_final i]
      exact (target.valid huG).symm
    rcases exists_kempeStep_singleton G c_final v (target v) hv hno with
      ⟨c_end, hstep_end, hcv_end, hrest_end⟩
    have hEq : c_end = target := by
      ext u
      by_cases hu : u = v
      · rw [hu, hcv_end]
      · rw [hrest_end u hu]
        rcases Fin.exists_castSucc_eq.mpr hu with ⟨i, rfl⟩
        exact congrArg Fin.val (hrest_final i)
    rw [← hEq]
    exact hreach_final.tail hstep_end

/-- Transporting `IsKempeChange` along a vertex permutation `e : Fin n ≃ Fin n`. -/
lemma isKempeChange_comap_equiv {n k : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    {c₁ c₂ : (G.comap e).Coloring (Fin k)}
    (hstep : IsKempeChange (G.comap e) c₁ c₂) :
    IsKempeChange G (c₁.comp ⟨e.symm, fun h => by simpa [SimpleGraph.comap_adj] using h⟩)
      (c₂.comp ⟨e.symm, fun h => by simpa [SimpleGraph.comap_adj] using h⟩) := by
  rcases hstep with ⟨a, b, hab, root, hspec⟩
  let G₁ := G.comap e
  let homInv : G →g G₁ := ⟨e.symm, fun h => by simpa [G₁, SimpleGraph.comap_adj] using h⟩
  let allowed₁ : Set (Fin n) := {v | c₁ v = a ∨ c₁ v = b}
  let allowed : Set (Fin n) := {v | (c₁.comp homInv) v = a ∨ (c₁.comp homInv) v = b}
  have hmem_iff : ∀ v : Fin n, v ∈ allowed ↔ e.symm v ∈ allowed₁ := by
    intro v; rfl
  have hroot_mem : e root.1 ∈ allowed := by
    rw [hmem_iff, Equiv.symm_apply_apply]
    exact root.2
  refine ⟨a, b, hab, ⟨e root.1, hroot_mem⟩, ?_⟩
  intro v
  have hcomp_iff : (∃ hv : v ∈ allowed, (G.induce allowed).Reachable ⟨e root.1, hroot_mem⟩ ⟨v, hv⟩) ↔
      (∃ hv₁ : e.symm v ∈ allowed₁, (G₁.induce allowed₁).Reachable root ⟨e.symm v, hv₁⟩) := by
    constructor
    · rintro ⟨hv, ⟨p⟩⟩
      refine ⟨(hmem_iff v).mp hv, ?_⟩
      let f : G.induce allowed →g G₁.induce allowed₁ :=
        { toFun := fun x => ⟨e.symm x.1, (hmem_iff x.1).mp x.2⟩
          map_rel' := fun hadj => by
            change G.Adj (e (e.symm _)) (e (e.symm _))
            simpa using hadj }
      have hp' := p.map f
      have hstart : f ⟨e root.1, hroot_mem⟩ = root := Subtype.ext (Equiv.symm_apply_apply e root.1)
      exact ⟨hp'.copy hstart rfl⟩
    · rintro ⟨hv₁, ⟨p⟩⟩
      refine ⟨(hmem_iff v).mpr hv₁, ?_⟩
      let g : G₁.induce allowed₁ →g G.induce allowed :=
        { toFun := fun x => ⟨e x.1, by rw [hmem_iff, Equiv.symm_apply_apply]; exact x.2⟩
          map_rel' := fun hadj => hadj }
      have hp' := p.map g
      have hend : g ⟨e.symm v, hv₁⟩ = ⟨v, (hmem_iff v).mpr hv₁⟩ :=
        Subtype.ext (Equiv.apply_symm_apply e v)
      exact ⟨hp'.copy rfl hend⟩
  constructor
  · intro h
    exact (hspec (e.symm v)).1 (hcomp_iff.mp h)
  · intro h
    exact (hspec (e.symm v)).2 (fun h' => h (hcomp_iff.mpr h'))

lemma isRecolorable_of_equiv {n k : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (h : IsRecolorable (G.comap e) k) : IsRecolorable G k := by
  intro source target
  let G₁ := G.comap e
  let hom : G₁ →g G := ⟨e, fun h => h⟩
  let homInv : G →g G₁ := ⟨e.symm, fun h => by simpa [G₁, SimpleGraph.comap_adj] using h⟩
  have hseq := h (source.comp hom) (target.comp hom)
  have hcomp_eq : ∀ c : G.Coloring (Fin k), (c.comp hom).comp homInv = c := by
    intro c; ext v; change (c (e (e.symm v))).val = (c v).val; rw [Equiv.apply_symm_apply]
  have hlift : ∀ c' : G₁.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G₁) (source.comp hom) c' →
      Relation.ReflTransGen (IsKempeChange G) ((source.comp hom).comp homInv) (c'.comp homInv) := by
    intro c' hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c₁ c₂ _ hstep ih =>
      exact ih.tail (isKempeChange_comap_equiv G e hstep)
  rw [← hcomp_eq source, ← hcomp_eq target]
  exact hlift (target.comp hom) hseq

lemma comap_deg_le {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin m ↪ Fin n) [DecidableRel (G.comap f).Adj] (i : Fin m) :
    (G.comap f).degree i ≤ G.degree (f i) := by
  have hinj : ((G.comap f).neighborFinset i).map f ⊆ G.neighborFinset (f i) := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
    exact (G.mem_neighborFinset (f i) (f j)).mpr (((G.comap f).mem_neighborFinset i j).mp hj)
  have hcard := Finset.card_le_card hinj
  rw [Finset.card_map, (G.comap f).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
  exact hcard

lemma comap_maxDegree_le {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin m ↪ Fin n) [DecidableRel (G.comap f).Adj] :
    (G.comap f).maxDegree ≤ G.maxDegree := by
  apply (G.comap f).maxDegree_le_of_forall_degree_le
  intro i
  exact (comap_deg_le G f i).trans (G.degree_le_maxDegree (f i))

lemma comap_cliqueNum_le {m n : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin m ↪ Fin n) :
    (G.comap f).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨t, ht⟩ := (G.comap f).exists_isNClique_cliqueNum
  have hcl : G.IsClique (↑(t.map f) : Set (Fin n)) := by
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => huv (congrArg f h)
    exact ht.isClique hi hj hij
  have hcard : (t.map f).card = (G.comap f).cliqueNum := by
    rw [Finset.card_map, ht.card_eq]
  simpa [hcard] using hcl.card_le_cliqueNum

/-- Walk-induction lemma: after deleting `Fin.last n`, any vertex that could reach a vertex
of degree `< k` in `G` can reach a vertex of degree `< k` in `G - last` (provided `Δ(G) ≤ k`). -/
lemma reachable_low_deg_after_erase {n k : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    [DecidableRel (G.comap Fin.castSucc).Adj]
    (hmax : G.maxDegree ≤ k) :
    ∀ {u v : Fin (n + 1)}, G.Walk u v →
      G.degree v < k →
      ∀ i : Fin n, u = i.castSucc →
        ∃ w : Fin n, (G.comap Fin.castSucc).Reachable i w ∧ (G.comap Fin.castSucc).degree w < k := by
  intro u v p
  induction p with
  | nil =>
    intro hv i hui
    subst hui
    have hle : (G.comap Fin.castSucc).degree i ≤ G.degree i.castSucc :=
      comap_deg_le G ⟨Fin.castSucc, Fin.castSucc_injective n⟩ i
    exact ⟨i, SimpleGraph.Reachable.refl i, lt_of_le_of_lt hle hv⟩
  | @cons a b c hadj p' ih =>
    intro hc i hai
    subst hai
    by_cases hbl : b = Fin.last n
    · subst hbl
      have hinj : (((G.comap Fin.castSucc).neighborFinset i).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ⊆
          (G.neighborFinset i.castSucc).erase (Fin.last n) := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
          (G.mem_neighborFinset i.castSucc j.castSucc).mpr
            (((G.comap Fin.castSucc).mem_neighborFinset i j).mp hj)⟩
      have hlast_mem : Fin.last n ∈ G.neighborFinset i.castSucc :=
        (G.mem_neighborFinset i.castSucc (Fin.last n)).mpr hadj
      have hcard := Finset.card_le_card hinj
      rw [Finset.card_map, (G.comap Fin.castSucc).card_neighborFinset_eq_degree] at hcard
      have herase : ((G.neighborFinset i.castSucc).erase (Fin.last n)).card + 1 = G.degree i.castSucc := by
        rw [Finset.card_erase_add_one hlast_mem, G.card_neighborFinset_eq_degree]
      have hle : G.degree i.castSucc ≤ k := (G.degree_le_maxDegree i.castSucc).trans hmax
      exact ⟨i, SimpleGraph.Reachable.refl i, by omega⟩
    · rcases Fin.exists_castSucc_eq.mpr hbl with ⟨j, hjb⟩
      rcases ih hc j hjb.symm with ⟨w, hw_reach, hw_deg⟩
      have hadj' : (G.comap Fin.castSucc).Adj i j := by
        change G.Adj i.castSucc j.castSucc
        rwa [hjb]
      exact ⟨w, (SimpleGraph.Adj.reachable hadj').trans hw_reach, hw_deg⟩

/-- Degeneracy Kempe-recolourability: if `Δ(G) ≤ k` and every vertex can reach a vertex of
degree `< k`, then `G` is `k`-Kempe-recolourable. -/
lemma recolorable_of_every_reachable_has_low_deg :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
      G.maxDegree ≤ k →
      (∀ u : Fin n, ∃ v : Fin n, G.Reachable u v ∧ G.degree v < k) →
      IsRecolorable G k := by
  intro n
  induction n with
  | zero =>
    intro G _ k _ _ source target
    have hEq : source = target := by ext x; exact x.elim0
    rw [hEq]
  | succ n ih =>
    intro G _ k hmax hlow
    rcases hlow (Fin.last n) with ⟨v₀, _, hv₀_deg⟩
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap v₀ (Fin.last n)
    let H : SimpleGraph (Fin (n + 1)) := G.comap e
    let decH : DecidableRel H.Adj := fun a b => ‹DecidableRel G.Adj› (e a) (e b)
    apply isRecolorable_of_equiv G e
    have hH_deg : ∀ x : Fin (n + 1), H.degree x = G.degree (e x) := by
      intro x
      have heq : (H.neighborFinset x).map e.toEmbedding = G.neighborFinset (e x) := by
        ext u
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, H, SimpleGraph.mem_neighborFinset,
          SimpleGraph.comap_adj]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hu; exact ⟨e.symm u, by simpa using hu, Equiv.apply_symm_apply e u⟩
      have hcard := congrArg Finset.card heq
      rw [Finset.card_map, H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
      exact hcard
    have hH_last : H.degree (Fin.last n) < k := by
      rw [hH_deg (Fin.last n)]
      dsimp [e]
      rw [Equiv.swap_apply_right]
      exact hv₀_deg
    have hH_max : H.maxDegree ≤ k :=
      (comap_maxDegree_le G e.toEmbedding).trans hmax
    have hH_low : ∀ u : Fin (n + 1), ∃ v : Fin (n + 1), H.Reachable u v ∧ H.degree v < k := by
      intro u
      rcases hlow (e u) with ⟨v, ⟨p⟩, hv_deg⟩
      let homInv : G →g H := ⟨e.symm, fun h => by simpa [H, SimpleGraph.comap_adj] using h⟩
      refine ⟨e.symm v, ?_, ?_⟩
      · have hp' := p.map homInv
        have hstart : homInv (e u) = u := Equiv.symm_apply_apply e u
        exact ⟨hp'.copy hstart rfl⟩
      · rw [hH_deg, Equiv.apply_symm_apply]; exact hv_deg
    apply isRecolorable_of_erase_last_deg_lt H hH_last
    let H' : SimpleGraph (Fin n) := H.comap Fin.castSucc
    let decH' : DecidableRel H'.Adj := fun i j => decH i.castSucc j.castSucc
    apply ih H' k ((comap_maxDegree_le H ⟨Fin.castSucc, Fin.castSucc_injective n⟩).trans hH_max)
    intro i
    rcases hH_low i.castSucc with ⟨v, ⟨p⟩, hv_deg⟩
    exact reachable_low_deg_after_erase H hH_max p hv_deg i rfl

/-- Lifting a Kempe step from a union-component `S` (no edges between `S` and `Sᶜ`) to `G`,
keeping all vertices outside `S` fixed. -/
lemma lift_kempeStep_component {n m k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (e : Fin m ≃ S)
    (hclosed : ∀ u v : Fin n, G.Adj u v → (u ∈ S ↔ v ∈ S))
    (c₁ : G.Coloring (Fin k))
    (c₁' c₂' : (G.comap (Subtype.val ∘ e)).Coloring (Fin k))
    (hrest : ∀ i : Fin m, c₁ (e i).1 = c₁' i)
    (hkempe : IsKempeChange (G.comap (Subtype.val ∘ e)) c₁' c₂') :
    ∃ c₂ : G.Coloring (Fin k),
      IsKempeChange G c₁ c₂ ∧
      (∀ i : Fin m, c₂ (e i).1 = c₂' i) ∧
      (∀ u : Fin n, u ∉ S → c₂ u = c₁ u) := by
  let f : Fin m → Fin n := fun i => (e i).1
  let GS : SimpleGraph (Fin m) := G.comap f
  rcases hkempe with ⟨a, b, hab, root', hspec'⟩
  let allowed' : Set (Fin m) := {i | c₁' i = a ∨ c₁' i = b}
  let allowed : Set (Fin n) := {v | c₁ v = a ∨ c₁ v = b}
  have hmem_f : ∀ i : Fin m, f i ∈ allowed ↔ i ∈ allowed' := by
    intro i; simp only [allowed, allowed', Set.mem_ofPred_eq, f, hrest i]
  have hroot_mem : f root'.1 ∈ allowed := (hmem_f root'.1).mpr root'.2
  rcases exists_kempeStep G c₁ a b hab ⟨f root'.1, hroot_mem⟩ with ⟨c₂, hstep, hspec⟩
  have hreach_in_S : ∀ {u v : allowed},
      (G.induce allowed).Reachable u v → u.1 ∈ S → v.1 ∈ S := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hx
      exact ih ((hclosed x.1 y.1 hadj).mp hx)
  have hwalk_to_GS : ∀ {u v : allowed} (p : (G.induce allowed).Walk u v),
      u.1 ∈ S →
      ∀ (i j : Fin m) (hi : i ∈ allowed') (hj : j ∈ allowed'),
        u.1 = f i → v.1 = f j →
        (GS.induce allowed').Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro u v p
    induction p with
    | nil =>
      intro _ i j hi hj hui hvj
      have hij : i = j := by
        apply e.injective
        exact Subtype.ext (hui.symm.trans hvj)
      subst hij
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj q ih =>
      intro hx i j hi hj hxi hzj
      have hyS : y.1 ∈ S := (hclosed x.1 y.1 hadj).mp hx
      let t : Fin m := e.symm ⟨y.1, hyS⟩
      have hft : f t = y.1 := congrArg Subtype.val (Equiv.apply_symm_apply e ⟨y.1, hyS⟩)
      have ht_mem : t ∈ allowed' := (hmem_f t).mp (hft.symm ▸ y.2)
      have hadj' : (GS.induce allowed').Adj ⟨i, hi⟩ ⟨t, ht_mem⟩ := by
        change G.Adj (f i) (f t)
        rw [← hxi, hft]
        exact hadj
      exact (SimpleGraph.Adj.reachable hadj').trans (ih hyS t j ht_mem hj hft.symm hzj)
  refine ⟨c₂, hstep, ?_, ?_⟩
  · intro i
    have hi_iff : (∃ hi : f i ∈ allowed, (G.induce allowed).Reachable ⟨f root'.1, hroot_mem⟩ ⟨f i, hi⟩) ↔
        (∃ hi' : i ∈ allowed', (GS.induce allowed').Reachable root' ⟨i, hi'⟩) := by
      constructor
      · rintro ⟨hi, ⟨p⟩⟩
        have hi' : i ∈ allowed' := (hmem_f i).mp hi
        exact ⟨hi', hwalk_to_GS p (e root'.1).2 root'.1 i root'.2 hi' rfl rfl⟩
      · rintro ⟨hi', ⟨p⟩⟩
        refine ⟨(hmem_f i).mpr hi', ?_⟩
        let g : GS.induce allowed' →g G.induce allowed :=
          { toFun := fun x => ⟨f x.1, (hmem_f x.1).mpr x.2⟩
            map_rel' := fun hadj => hadj }
        exact ⟨p.map g⟩
    by_cases hcomp : ∃ hi' : i ∈ allowed', (GS.induce allowed').Reachable root' ⟨i, hi'⟩
    · rw [(hspec (f i)).1 (hi_iff.mpr hcomp), (hspec' i).1 hcomp, hrest i]
    · rw [(hspec (f i)).2 (fun h => hcomp (hi_iff.mp h)), (hspec' i).2 hcomp, hrest i]
  · intro u huS
    have hu_not : ¬ ∃ hu : u ∈ allowed, (G.induce allowed).Reachable ⟨f root'.1, hroot_mem⟩ ⟨u, hu⟩ := by
      rintro ⟨hu, hreach⟩
      exact huS (hreach_in_S hreach (e root'.1).2)
    exact (hspec u).2 hu_not

/-- Connected-component reduction: if every connected induced subgraph of `G` (with
`maxDegree ≤ Δ(G)` and `cliqueNum ≤ ω(G)`) is `k`-Kempe-recolourable, then so is `G`. -/
lemma recolorable_of_connected_subgraphs :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
      letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
      (∀ (m : ℕ) (C : SimpleGraph (Fin m)),
        letI : DecidableRel C.Adj := fun a b => Classical.propDecidable (C.Adj a b)
        C.Connected → C.maxDegree ≤ G.maxDegree → C.cliqueNum ≤ G.cliqueNum →
          IsRecolorable C k) →
      IsRecolorable G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G k hconn
    let decG : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · intro source target
      have hEq : source = target := by ext x; exact x.elim0
      rw [hEq]
    · by_cases hGconn : G.Connected
      · exact hconn n G hGconn le_rfl le_rfl
      · classical
        have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
        have hnotPre : ¬ G.Preconnected := fun hp => hGconn ⟨hp⟩
        unfold SimpleGraph.Preconnected at hnotPre
        push Not at hnotPre
        rcases hnotPre with ⟨v₀, v₁, hnot_reach⟩
        let S : Finset (Fin n) := Finset.univ.filter (fun u => G.Reachable v₀ u)
        let T : Finset (Fin n) := Finset.univ \ S
        have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
        have hv₁T : v₁ ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₁, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot_reach⟩
        have hS_lt : S.card < n := by
          have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ S, fun h => by
              have : v₁ ∈ S := h ▸ Finset.mem_univ v₁
              exact (Finset.mem_sdiff.mp hv₁T).2 this⟩
          simpa using Finset.card_lt_card hsub
        have hT_lt : T.card < n := by
          have hsub : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ T, fun h => by
              have : v₀ ∈ T := h ▸ Finset.mem_univ v₀
              exact (Finset.mem_sdiff.mp this).2 hv₀S⟩
          simpa using Finset.card_lt_card hsub
        have hS_closed : ∀ u v : Fin n, G.Adj u v → (u ∈ S ↔ v ∈ S) := by
          intro u v huv
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
        have hT_closed : ∀ u v : Fin n, G.Adj u v → (u ∈ T ↔ v ∈ T) := by
          intro u v huv
          simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact not_congr (hS_closed u v huv)
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let eT : Fin T.card ≃ T := T.equivFin.symm
        let fS : Fin S.card ↪ Fin n := ⟨fun i => (eS i).1, fun _ _ h => eS.injective (Subtype.ext h)⟩
        let fT : Fin T.card ↪ Fin n := ⟨fun i => (eT i).1, fun _ _ h => eT.injective (Subtype.ext h)⟩
        let GS : SimpleGraph (Fin S.card) := G.comap fS
        let GT : SimpleGraph (Fin T.card) := G.comap fT
        let decGS : DecidableRel GS.Adj := fun a b => Classical.propDecidable (GS.Adj a b)
        let decGT : DecidableRel GT.Adj := fun a b => Classical.propDecidable (GT.Adj a b)
        have hGS_rec : IsRecolorable GS k := ih S.card hS_lt GS k (fun m C hC hCm hCw =>
          hconn m C hC (hCm.trans (comap_maxDegree_le G fS)) (hCw.trans (comap_cliqueNum_le G fS)))
        have hGT_rec : IsRecolorable GT k := ih T.card hT_lt GT k (fun m C hC hCm hCw =>
          hconn m C hC (hCm.trans (comap_maxDegree_le G fT)) (hCw.trans (comap_cliqueNum_le G fT)))
        intro source target
        let homS : GS →g G := ⟨fS, fun h => h⟩
        let homT : GT →g G := ⟨fT, fun h => h⟩
        have hseqS := hGS_rec (source.comp homS) (target.comp homS)
        have hliftS : ∀ (c' : GS.Coloring (Fin k)),
            Relation.ReflTransGen (IsKempeChange GS) (source.comp homS) c' →
            ∃ c : G.Coloring (Fin k),
              Relation.ReflTransGen (IsKempeChange G) source c ∧
              (∀ i : Fin S.card, c (eS i).1 = c' i) ∧
              (∀ u : Fin n, u ∉ S → c u = source u) := by
          intro c' hw
          induction hw with
          | refl => exact ⟨source, Relation.ReflTransGen.refl, fun _ => rfl, fun _ _ => rfl⟩
          | @tail c₁' c₂' _ hstep ihw =>
            rcases ihw with ⟨c₁, hreach, hrestS, hfixT⟩
            rcases lift_kempeStep_component G S eS hS_closed c₁ c₁' c₂' hrestS hstep with
              ⟨c₂, hstepG, hrestS₂, hfixT₂⟩
            exact ⟨c₂, hreach.tail hstepG, hrestS₂, fun u hu => (hfixT₂ u hu).trans (hfixT u hu)⟩
        rcases hliftS (target.comp homS) hseqS with ⟨cmid, hreach1, hmidS, hmidT⟩
        have hcmid_T : cmid.comp homT = source.comp homT := by
          ext i
          have hiT : (eT i).1 ∉ S := (Finset.mem_sdiff.mp (eT i).2).2
          exact congrArg Fin.val (hmidT (eT i).1 hiT)
        have hseqT : Relation.ReflTransGen (IsKempeChange GT) (cmid.comp homT) (target.comp homT) := by
          rw [hcmid_T]
          exact hGT_rec (source.comp homT) (target.comp homT)
        have hliftT : ∀ (c' : GT.Coloring (Fin k)),
            Relation.ReflTransGen (IsKempeChange GT) (cmid.comp homT) c' →
            ∃ c : G.Coloring (Fin k),
              Relation.ReflTransGen (IsKempeChange G) cmid c ∧
              (∀ i : Fin T.card, c (eT i).1 = c' i) ∧
              (∀ u : Fin n, u ∉ T → c u = cmid u) := by
          intro c' hw
          induction hw with
          | refl => exact ⟨cmid, Relation.ReflTransGen.refl, fun _ => rfl, fun _ _ => rfl⟩
          | @tail c₁' c₂' _ hstep ihw =>
            rcases ihw with ⟨c₁, hreach, hrestT, hfixS⟩
            rcases lift_kempeStep_component G T eT hT_closed c₁ c₁' c₂' hrestT hstep with
              ⟨c₂, hstepG, hrestT₂, hfixS₂⟩
            exact ⟨c₂, hreach.tail hstepG, hrestT₂, fun u hu => (hfixS₂ u hu).trans (hfixS u hu)⟩
        rcases hliftT (target.comp homT) hseqT with ⟨cfinal, hreach2, hfinT, hfinS⟩
        have hEq : cfinal = target := by
          ext u
          by_cases hu : u ∈ S
          · have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hu
            have h1 := hfinS u huT
            let i := eS.symm ⟨u, hu⟩
            have hi : (eS i).1 = u := congrArg Subtype.val (Equiv.apply_symm_apply eS ⟨u, hu⟩)
            have h2 : cmid u = target u := by
              have h2' := hmidS i
              change cmid (eS i).1 = target (eS i).1 at h2'
              rwa [hi] at h2'
            exact congrArg Fin.val (h1.trans h2)
          · have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
            let i := eT.symm ⟨u, huT⟩
            have hi : (eT i).1 = u := congrArg Subtype.val (Equiv.apply_symm_apply eT ⟨u, huT⟩)
            have h2 : cfinal u = target u := by
              have h2' := hfinT i
              change cfinal (eT i).1 = target (eT i).1 at h2'
              rwa [hi] at h2'
            exact congrArg Fin.val h2
        rw [← hEq]
        exact hreach1.trans hreach2

theorem main : H1 → H2 → OMA.R_arxiv_2502_10147_R1.H2 := by
  intro h1 h2 n G k hdeg4 homega_le hk_le hbound
  let decG : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  apply recolorable_of_connected_subgraphs n G k
  intro m C hCconn hCm hCw
  let decC : DecidableRel C.Adj := fun a b => Classical.propDecidable (C.Adj a b)
  have hCbound : C.cliqueNum + 2 * (C.maxDegree + 1) ≤ 3 * k := by omega
  rcases lt_trichotomy C.maxDegree k with hlt | heq | hgt
  · apply recolorable_of_every_reachable_has_low_deg m C k (le_of_lt hlt)
    intro u
    exact ⟨u, SimpleGraph.Reachable.refl u, lt_of_le_of_lt (C.degree_le_maxDegree u) hlt⟩
  · subst heq
    by_cases hreg : ∀ v : Fin m, C.degree v = C.maxDegree
    · have hCw_le : C.cliqueNum + 2 ≤ C.maxDegree := by omega
      have hCpos : 0 < C.maxDegree := by omega
      have hCw2 : 2 ≤ C.cliqueNum :=
        OMA.R_arxiv_2502_10147_R1.two_le_cliqueNum_of_maxDegree_pos C hCpos
      have hCdeg4 : 4 ≤ C.maxDegree := by omega
      exact h1 m C hCconn hreg hCdeg4 hCw_le
    · push Not at hreg
      rcases hreg with ⟨v₀, hv₀⟩
      have hv₀_lt : C.degree v₀ < C.maxDegree :=
        lt_of_le_of_ne (C.degree_le_maxDegree v₀) hv₀
      apply recolorable_of_every_reachable_has_low_deg m C C.maxDegree le_rfl
      intro u
      exact ⟨v₀, hCconn u v₀, hv₀_lt⟩
  · have hCw_le : C.cliqueNum + 5 ≤ C.maxDegree := by omega
    have hCpos : 0 < C.maxDegree := by omega
    have hCw2 : 2 ≤ C.cliqueNum :=
      OMA.R_arxiv_2502_10147_R1.two_le_cliqueNum_of_maxDegree_pos C hCpos
    have hCdeg7 : 7 ≤ C.maxDegree := by omega
    have hk6 : 6 ≤ k := by omega
    exact h2 m C k hCconn hCdeg7 hCw_le hk6 hgt hCbound

end OMA.R_arxiv_2502_10147_R1_H2_R1
