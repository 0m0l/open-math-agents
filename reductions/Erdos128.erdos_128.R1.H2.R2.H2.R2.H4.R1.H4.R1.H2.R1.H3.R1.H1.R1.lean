import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1

/-!
Choose a residual five-cycle of maximum total degree. Its double-neighbor profiles
give replacement bounds. An anchor above one quarter of the order bounds the
degrees of both its cycle neighbors.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-- All five anchors have degree at most one quarter of the order. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let b := n^2
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let A := N u∪N v
    let R := Set.univ \ A
    let D := d u+d v
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let t := ∑ x,d x^2
    G.CliqueFree 3 → 12 ≤ n → b < 9*e → 8*e ≤ b → ¬ G.Colorable 4 →
    11240*t+931*n^3 < 14163*n*e → (∀ I,G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
    (∀ x y,¬ G.Adj x y → 2*(N x∪N y).ncard < n) →
    10*n*e < 6*t+n^3 → 3*n*t+8*e^2 < 2*b*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*D → 93*n < 500*d u → 125*D < 89*n →
    (∀ x y,G.Adj x y → d x+d y ≤ D) → 250*E R < 11*b →
    (∀ x y,¬ (G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
    (b*d v < 25*E A*(n-2*d u) ∧ b*d u < 25*E A*(n-2*d v)) →
    (∃ x y,G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z,¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x∪N y∪N z).ncard) →
    (21 ≤ n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
    5+D ≤ n → (∀ x ∈ R,d x+(N x∩R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    ∀ c : Fin 5 → R, let g := fun i => (c i).1
    Function.Injective c → (∀ i,G.Adj (g i) (g (i+1))) →
    (∀ (x : R) i,G.Adj (g (i-1)) x.1 → G.Adj (g (i+1)) x.1 → d x.1 ≤ d (g i)) →
    (∀ f : Fin 5 → R,Function.Injective f → (∀ i,G.Adj (f i).1 (f (i+1)).1) →
      (∑ i,d (f i).1) ≤ ∑ i,d (g i)) →
    (∀ x y i j,G.Adj x y → G.Adj (g (i-1)) x → G.Adj (g (i+1)) x →
      G.Adj (g (j-1)) y → G.Adj (g (j+1)) y → j=i+1 ∨ j=i-1) →
    (∀ x,(univ.filter fun i => G.Adj x (g i)).card ≤ 2) →
    (∀ i,4*d (g i) ≤ n) →
    (∀ w : V → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    ∃ S : Set V,n ≤ 2*S.ncard+1 ∧ 50*E S ≤ b

/-- A high-degree anchor bounds the degrees of both of its cycle neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
    let n := Fintype.card V
    let b := n^2
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let A := N u∪N v
    let R := Set.univ \ A
    let D := d u+d v
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let t := ∑ x,d x^2
    G.CliqueFree 3 → 12 ≤ n → b < 9*e → 8*e ≤ b → ¬ G.Colorable 4 →
    11240*t+931*n^3 < 14163*n*e → (∀ I,G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ c : V → Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
    (∀ x y,¬ G.Adj x y → 2*(N x∪N y).ncard < n) →
    10*n*e < 6*t+n^3 → 3*n*t+8*e^2 < 2*b*e+6*(∑ x,d x^3) →
    (∀ x,4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    G.Adj u v → d u ≤ d v → n < 2*D → 93*n < 500*d u → 125*D < 89*n →
    (∀ x y,G.Adj x y → d x+d y ≤ D) → 250*E R < 11*b →
    (∀ x y,¬ (G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
    (b*d v < 25*E A*(n-2*d u) ∧ b*d u < 25*E A*(n-2*d v)) →
    (∃ x y,G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z,¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x∪N y∪N z).ncard) →
    (21 ≤ n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
    5+D ≤ n → (∀ x ∈ R,d x+(N x∩R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    ∀ c : Fin 5 → R, let g := fun i => (c i).1
    Function.Injective c → (∀ i,G.Adj (g i) (g (i+1))) →
    (∀ (x : R) i,G.Adj (g (i-1)) x.1 → G.Adj (g (i+1)) x.1 → d x.1 ≤ d (g i)) →
    (∀ f : Fin 5 → R,Function.Injective f → (∀ i,G.Adj (f i).1 (f (i+1)).1) →
      (∑ i,d (f i).1) ≤ ∑ i,d (g i)) →
    (∀ x y i j,G.Adj x y → G.Adj (g (i-1)) x → G.Adj (g (i+1)) x →
      G.Adj (g (j-1)) y → G.Adj (g (j+1)) y → j=i+1 ∨ j=i-1) →
    (∀ x,(univ.filter fun i => G.Adj x (g i)).card ≤ 2) →
    (∃ i,n < 4*d (g i) ∧ n+4*d (g (i-1)) < 4*D ∧ n+4*d (g (i+1)) < 4*D) →
    (∀ w : V → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    ∃ S : Set V,n ≤ 2*S.ncard+1 ∧ 50*E S ≤ b


section Helpers

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

private def IsCycle {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : Prop :=
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) ∧ Function.Injective g

private def Hits {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) (x : V) (i : Fin 5) : Prop :=
  G.Adj (g (i - 1)).1 x ∧ G.Adj (g (i + 1)).1 x

private noncomputable def degree_sum {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : ℕ :=
  ∑ i, (G.neighborSet (g i).1).ncard

private lemma prev_next (i : Fin 5) : (i - 1) + 1 = i :=
  (by decide : ∀ i : Fin 5, (i - 1) + 1 = i) i

private lemma next_prev (i : Fin 5) : (i + 1) - 1 = i :=
  (by decide : ∀ i : Fin 5, (i + 1) - 1 = i) i

private lemma triangle {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  classical
  exact ht {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

private lemma cycle_hits_unique {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g)
    {i j : Fin 5} (hh : Hits g (g j).1 i) : j = i := by
  have positions : j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = (i + 1) + 1 ∨ j = (i - 1) - 1 :=
    (by decide : ∀ i j : Fin 5,
      j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = (i + 1) + 1 ∨ j = (i - 1) - 1) i j
  rcases positions with h | rfl | rfl | rfl | rfl
  · exact h
  · exact (hh.2.ne rfl).elim
  · exact (hh.1.ne rfl).elim
  · have eq : (((i + 1) + 1) + 1) + 1 = i - 1 :=
      (by decide : ∀ i : Fin 5, (((i + 1) + 1) + 1) + 1 = i - 1) i
    have h := hg.1 (((i + 1) + 1) + 1)
    rw [eq] at h
    exact (triangle ht (hg.1 ((i + 1) + 1)) hh.1.symm h).elim
  · have eq : ((i + 1) + 1) + 1 = (i - 1) - 1 :=
      (by decide : ∀ i : Fin 5, ((i + 1) + 1) + 1 = (i - 1) - 1) i
    have h := hg.1 ((i + 1) + 1)
    rw [eq] at h
    exact (triangle ht hh.2.symm h.symm (hg.1 (i + 1))).elim

private lemma replace_cycle {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g)
    (i : Fin 5) (x : remainder G u v) (hx : Hits g x.1 i) :
    IsCycle (Function.update g i x) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      have ne : i + 1 ≠ i := (by decide : ∀ i : Fin 5, i + 1 ≠ i) i
      simpa only [Function.update_self, Function.update_of_ne ne] using hx.2.symm
    · by_cases hk : j + 1 = i
      · have eq : j = i - 1 := by rw [← hk, next_prev]
        rw [Function.update_of_ne hj, hk, Function.update_self, eq]
        exact hx.1
      · simpa only [Function.update_of_ne hj, Function.update_of_ne hk] using hg.1 j
  · intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact (hb (cycle_hits_unique ht hg (hab ▸ hx))).elim
    · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact (ha (cycle_hits_unique ht hg (hab.symm ▸ hx))).elim
    · exact hg.2 (by simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hab)

private lemma best_cycle {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) (f : Fin 5 → remainder G u v) (hf : IsCycle f) :
    ∃ g : Fin 5 → remainder G u v, IsCycle g ∧
      (∀ f : Fin 5 → remainder G u v, IsCycle f → degree_sum f ≤ degree_sum g) ∧
      ∀ (x : remainder G u v) i, Hits g x.1 i →
        (G.neighborSet x.1).ncard ≤ (G.neighborSet (g i).1).ncard := by
  classical
  let s := univ.filter (fun g : Fin 5 → remainder G u v => IsCycle g)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image s degree_sum
    ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
  have hg' := (mem_filter.mp hg).2
  refine ⟨g, hg', fun f hf => hmax f (mem_filter.mpr ⟨mem_univ _, hf⟩), fun x i hx => ?_⟩
  have h := hmax (Function.update g i x)
    (mem_filter.mpr ⟨mem_univ _, replace_cycle ht hg' i x hx⟩)
  unfold degree_sum at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  simp only [Function.update_self] at h
  have he : (∑ j ∈ (univ : Finset (Fin 5)).erase i,
      (G.neighborSet (Function.update g i x j).1).ncard) =
      ∑ j ∈ (univ : Finset (Fin 5)).erase i, (G.neighborSet (g j).1).ncard :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he] at h
  exact Nat.le_of_add_le_add_left h

private lemma cycle_filter {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g) (x : V) :
    (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2 := by
  apply (by decide : ∀ s : Finset (Fin 5), (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2)
  intro i hi hi'
  exact triangle ht (mem_filter.mp hi).2 (mem_filter.mp hi').2 (hg.1 i)

private lemma adjacent_centers {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} {x y : V} {i j : Fin 5}
    (hxy : G.Adj x y) (hx : Hits g x i) (hy : Hits g y j) :
    j = i + 1 ∨ j = i - 1 := by
  by_contra h
  have shared : ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1) :=
    (by decide : ∀ i j : Fin 5, ¬ (j = i + 1 ∨ j = i - 1) →
      ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1)) i j h
  obtain ⟨k, hkx, hky⟩ := shared
  have adjx : G.Adj (g k).1 x := hkx.elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hx.2)
  have adjy : G.Adj (g k).1 y := hky.elim (fun e => e.symm ▸ hy.1) (fun e => e.symm ▸ hy.2)
  exact triangle ht adjx adjy hxy

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  classical
  intro hl hh V _ G _ u v n e N d E R ht hn hlo hhi hnot4 hmom hind hnot5 hpair
    hquad hcubic hcompl _ hcap huv hord hlarge hdu hmax hR hnot2 hq hlight htriple hC4
    k hfit f hloop hf hinj _ _ hcuts
  have hfit5 : 5 + (d u + d v) ≤ n := by omega
  have hdis : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro x hux hvx
    have hu : G.Adj u x := hux
    have hv : G.Adj v x := hvx
    exact (G.isIndepSet_neighborSet_of_triangleFree ht x) hu.symm hv.symm huv.ne huv
  have hres (x : V) (hx : x ∈ Set.univ \ (N u ∪ N v)) :
      d x + (N x ∩ (Set.univ \ (N u ∪ N v))).ncard + d u + d v ≤
        2 * ((n - 1) / 2) := by
    have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
    have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
    have hU := hpair x u hxu
    have hV := hpair x v hxv
    have hcountU := Set.ncard_union_add_ncard_inter (N x) (N u)
    have hcountV := Set.ncard_union_add_ncard_inter (N x) (N v)
    have hsplit : (N x ∩ N u).ncard + (N x ∩ N v).ncard +
        (N x ∩ (Set.univ \ (N u ∪ N v))).ncard = (N x).ncard := by
      have hsplit' := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x) (N u ∪ N v)
      rw [Set.inter_union_distrib_left, Set.ncard_union_eq
          (hdis.mono Set.inter_subset_right Set.inter_subset_right)] at hsplit'
      have hset : N x ∩ (Set.univ \ (N u ∪ N v)) = N x \ (N u ∪ N v) := by
        ext y
        simp
      rwa [hset]
    change 2 * (N x ∪ N u).ncard < n at hU
    change 2 * (N x ∪ N v).ncard < n at hV
    change (N x).ncard + _ + (N u).ncard + (N v).ncard ≤ _
    omega
  let f' : Fin 5 → remainder G u v := fun i => f i.1
  have hf' : IsCycle f' := by
    refine ⟨?_, ?_⟩
    · intro i
      have hs : f' (i + 1) = f (i.1 + 1) := by
        fin_cases i <;> first | rfl | exact hloop.symm
      rw [hs]
      exact hf i.1 i.2
    · intro i j heq
      apply Fin.ext
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact False.elim (hinj _ _ h j.2 heq)
      · exact h
      · exact False.elim (hinj _ _ h i.2 heq.symm)
  obtain ⟨g, hg, hbest, hreplace⟩ := best_cycle ht f' hf'
  have hpatch : ∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 →
      d x.1 ≤ d (g i).1 := fun x i h₁ h₂ => hreplace x i ⟨h₁, h₂⟩
  have hbest' : ∀ c : Fin 5 → R, Function.Injective c →
      (∀ i, G.Adj (c i).1 (c (i+1)).1) →
      (∑ i, d (c i).1) ≤ ∑ i, d (g i).1 :=
    fun c hc hadj => hbest c ⟨hadj, hc⟩
  have hcenters : ∀ x y i j, G.Adj x y → G.Adj (g (i-1)).1 x → G.Adj (g (i+1)).1 x →
      G.Adj (g (j-1)).1 y → G.Adj (g (j+1)).1 y → j = i+1 ∨ j = i-1 :=
    fun x y i j hxy h₁ h₂ h₃ h₄ => adjacent_centers ht hxy ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  by_cases hlow : ∀ i, 4 * d (g i).1 ≤ n
  · exact hl V G u v ht hn hlo hhi hnot4 hmom hind hnot5 hpair hquad hcubic hcompl
      huv hord hlarge hdu (hcap u v huv) hmax hR hnot2 hq hlight htriple hC4 hfit5
      hres g hg.2 hg.1 hpatch hbest' hcenters (cycle_filter ht hg) hlow hcuts
  · push Not at hlow
    obtain ⟨i, hi⟩ := hlow
    have hleft := hmax _ _ (hg.1 (i-1))
    rw [prev_next] at hleft
    have hright := hmax _ _ (hg.1 i)
    have hleft' : n + 4 * d (g (i-1)).1 < 4 * (d u + d v) := by
      change d (g (i-1)).1 + d (g i).1 ≤ d u + d v at hleft
      omega
    have hright' : n + 4 * d (g (i+1)).1 < 4 * (d u + d v) := by
      change d (g i).1 + d (g (i+1)).1 ≤ d u + d v at hright
      omega
    exact hh V G u v ht hn hlo hhi hnot4 hmom hind hnot5 hpair hquad hcubic hcompl
      huv hord hlarge hdu (hcap u v huv) hmax hR hnot2 hq hlight htriple hC4 hfit5
      hres g hg.2 hg.1 hpatch hbest' hcenters (cycle_filter ht hg) ⟨i, hi, hleft', hright'⟩ hcuts

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
