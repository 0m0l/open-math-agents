import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2

/-!
# Induced forest bounds for odd cycle targets

Write N = 2k+1 and d = N-2. In a vertex-minimal obstruction, every
nonempty induced forest with t vertices, c components and b edges
leaving the forest satisfies t < d(b-c). In particular a thread with
two boundary edges has at most d-1 internal vertices.

A nonempty list with positive deficit loses at least one unit of deficit
when transported to the parent, by expansion in the odd cycle. We track the total deficit on
every subset. Minimizing a forest potential supplies all the subset
inequalities simultaneously, even when some branches have full lists.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1

open scoped Fin.CommRing
open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph Finset

variable {V : Type}

private def near {n : ℕ} (L : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun y => ∃ z ∈ L, (cycleGraph n).Adj z y

private lemma grow (m : ℕ) (L : Finset (Fin (2*m+1+2))) (hL : L.Nonempty) :
    near L = univ ∨ L.card < (near L).card := by
  let n := 2*m+1+2
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  have hp (z : Fin n) (hz : z ∈ L) : z + 1 ∈ near L :=
    mem_filter.mpr ⟨mem_univ _, z, hz, cycleGraph_adj.mpr (.inr (by abel))⟩
  have hm (z : Fin n) (hz : z ∈ L) : z - 1 ∈ near L :=
    mem_filter.mpr ⟨mem_univ _, z, hz, cycleGraph_adj.mpr (.inl (by abel))⟩
  by_cases h : L.card < (near L).card
  · exact .inr h
  left
  have he : L.image (fun z => z - 1) = near L := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hm
    · rw [card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)]
      omega
  have step (x : Fin n) (hx : x ∈ L) : x + 1 + 1 ∈ L := by
    obtain ⟨z,hz,ez⟩ := mem_image.mp (he.symm ▸ hp x hx : x + 1 ∈ L.image (fun z => z - 1))
    rwa [← ez, sub_add_cancel]
  have iter (x : Fin n) (hx : x ∈ L) (i : ℕ) : x + ↑(2*i) ∈ L := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat]
      convert step _ ih using 1
      ring
  have next (x : Fin n) (hx : x ∈ L) : x + 1 ∈ L := by
    have h' := iter x hx (m+2)
    rw [show 2*(m+2) = n+1 by dsimp [n]; omega, Nat.cast_add, Fin.natCast_self,
      zero_add, Nat.cast_one] at h'
    exact h'
  obtain ⟨x,hx⟩ := hL
  have all (i : ℕ) : (x : Fin n) + ↑i ∈ L := by
    induction i with
    | zero => simpa
    | succ i ih => rw [Nat.cast_succ, ← add_assoc]; exact next _ ih
  apply eq_univ_of_forall
  intro y
  have hy := all ((y - 1 - x : Fin n).val)
  rw [Fin.cast_val_eq_self, add_sub_cancel] at hy
  simpa using hp _ hy

private lemma loss {n : ℕ} (L : Finset (Fin n)) :
    ((Lᶜ.card : ℕ) : ℤ) = (n : ℤ) - L.card := by
  have hl := card_le_univ L
  simp only [Fintype.card_fin] at hl
  rw [card_compl, Fintype.card_fin, Nat.cast_sub hl]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of directed incidences from one set to another. -/
private def arcs (A B : Finset V) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℤ) else 0

/-- The induced forest condition in edge-count form. -/
private def Sparse (T : Finset V) : Prop :=
  ∀ J ⊆ T, J.Nonempty → arcs G J J < 2 * J.card

omit [DecidableEq V] in
private lemma flip (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma splitLeft {A B : Finset V} (h : A ⊆ B) (S : Finset V) :
    arcs G (B \ A) S + arcs G A S = arcs G B S := sum_sdiff h

private lemma splitRight {A B : Finset V} (h : A ⊆ B) (S : Finset V) :
    arcs G S (B \ A) + arcs G S A = arcs G S B := by
  rw [flip G S, flip G S A, flip G S B]
  exact splitLeft G h S

private lemma ins (J : Finset V) (x : V) (hx : x ∉ J) :
    arcs G (insert x J) (insert x J) =
      arcs G J J + 2 * ((J.filter (G.Adj x)).card : ℤ) := by
  have h (S : Finset V) : arcs G (insert x J) S =
      ((S.filter (G.Adj x)).card : ℤ) + arcs G J S := by
    unfold arcs
    rw [sum_insert hx, sum_boole]
  rw [h, flip G J, h, filter_insert, if_neg (G.loopless.irrefl x)]
  ring

omit [DecidableEq V] in
private lemma leaf (T : Finset V) (ht : T.Nonempty) (hf : Sparse G T) :
    ∃ x ∈ T, (T.filter (G.Adj x)).card ≤ 1 := by
  by_contra! h
  have hh : (∑ _x ∈ T, (2 : ℤ)) ≤ arcs G T T := by
    apply sum_le_sum
    intro x hx
    rw [sum_boole]
    exact_mod_cast h x hx
  rw [sum_const, nsmul_eq_mul] at hh
  linarith [hf T Subset.rfl ht]




private def budget (m : ℕ) (L : V → Finset (Fin (2*m+1+2))) (T : Finset V) : Prop :=
  ∀ J ⊆ T, 2 * (∑ y ∈ J, ((L y)ᶜ.card : ℤ)) + (2*(m:ℤ)+1) * arcs G J J ≤
    (2*(2*(m:ℤ)+1)+2) * J.card

private def fits {n : ℕ} (S : Finset V) (f : V → Fin n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (cycleGraph n).Adj (f x) (f y)

private lemma cap {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∩ B)ᶜ.card : ℤ) ≤ (Aᶜ.card : ℤ) + Bᶜ.card := by
  rw [compl_inter]
  exact_mod_cast card_union_le Aᶜ Bᶜ

private theorem list_extension (m : ℕ) (T : Finset V) (hf : Sparse G T)
    (L : V → Finset (Fin (2*m+1+2))) (hb : budget G m L T) :
    ∃ f : V → Fin (2*m+1+2), (∀ x ∈ T, f x ∈ L x) ∧ fits G T f := by
  induction T using Finset.strongInductionOn generalizing L with
  | _ T ih =>
  rcases T.eq_empty_or_nonempty with rfl | ht
  · exact ⟨fun _ => 0, by simp, by simp [fits]⟩
  obtain ⟨x,hx,hd⟩ := leaf G T ht hf
  have hxL : (L x).Nonempty := by
    have hh := hb {x} (singleton_subset_iff.mpr hx)
    rw [sum_singleton, card_singleton, loss] at hh
    have hz : arcs G {x} {x} = 0 := by simp [arcs]
    rw [hz, mul_zero] at hh
    exact card_pos.mp (by omega)
  let K := near (L x)
  let L' : V → Finset (Fin (2*m+1+2)) :=
    fun y => if G.Adj x y then L y ∩ K else L y
  have hb' : budget G m L' (T.erase x) := by
    intro J hJ
    have hJT := hJ.trans (erase_subset x T)
    have hxJ : x ∉ J := fun h => notMem_erase x T (hJ h)
    have hm : (J.filter (G.Adj x)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hJT)).trans hd
    have hsum : (∑ y ∈ J, ((L' y)ᶜ.card : ℤ)) ≤
        (∑ y ∈ J, ((L y)ᶜ.card : ℤ)) + ((J.filter (G.Adj x)).card : ℤ) * Kᶜ.card := by
      have hcount : (∑ y ∈ J, if G.Adj x y then (Kᶜ.card : ℤ) else 0) =
          ((J.filter (G.Adj x)).card : ℤ) * Kᶜ.card := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [← hcount, ← sum_add_distrib]
      apply sum_le_sum
      intro y _
      by_cases ha : G.Adj x y
      · simpa only [L', if_pos ha] using cap (L y) K
      · simp [L', ha]
    have hj := hb J hJT
    rcases grow m (L x) hxL with hfull | hmore
    · have he : K = univ := hfull
      rw [he, compl_univ, card_empty, Nat.cast_zero, mul_zero] at hsum
      linarith
    rcases Nat.eq_zero_or_pos (J.filter (G.Adj x)).card with he | he
    · rw [he, Nat.cast_zero, zero_mul] at hsum
      linarith
    have he1 : (J.filter (G.Adj x)).card = 1 := by omega
    have hl : (Kᶜ.card : ℤ) + 1 ≤ ((L x)ᶜ.card : ℤ) := by
      rw [loss, loss]
      change (L x).card < K.card at hmore
      omega
    have hi := hb (insert x J) (insert_subset hx hJT)
    rw [sum_insert hxJ, ins G J x hxJ, he1, card_insert_of_notMem hxJ,
      Nat.cast_add, Nat.cast_one] at hi
    rw [he1, Nat.cast_one, one_mul] at hsum
    linarith

  obtain ⟨f,hl,hf'⟩ := ih (T.erase x) (erase_ssubset hx)
    (fun J h => hf J (h.trans (erase_subset x T))) L' hb'
  have choose : ∃ z ∈ L x, ∀ y ∈ T, G.Adj x y → (cycleGraph _).Adj z (f y) := by
    by_cases h : (T.filter (G.Adj x)).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyt,ha⟩ := mem_filter.mp hy
      have hyL := hl y (mem_erase.mpr ⟨ha.ne.symm,hyt⟩)
      simp only [L', if_pos ha, mem_inter] at hyL
      obtain ⟨z,hz,hzy⟩ := (mem_filter.mp hyL.2).2
      refine ⟨z,hz,fun w hw hwx => ?_⟩
      rwa [show w = y from card_le_one.mp hd w (mem_filter.mpr ⟨hw,hwx⟩) y hy]
    obtain ⟨z,hz⟩ := hxL
    exact ⟨z,hz,fun y hy ha => (h ⟨y,mem_filter.mpr ⟨hy,ha⟩⟩).elim⟩
  obtain ⟨z,hz,hz'⟩ := choose
  refine ⟨fun y => if y = x then z else f y, ?_, ?_⟩
  · intro y hy
    by_cases he : y = x
    · simpa [he] using hz
    have hyL := hl y (mem_erase.mpr ⟨he,hy⟩)
    simp only [if_neg he]
    dsimp [L'] at hyL
    split at hyL
    · exact (mem_inter.mp hyL).1
    · exact hyL
  · intro y hy w hw ha
    by_cases ey : y = x
    · subst y
      simpa [ha.ne.symm] using hz' w hw ha
    by_cases ew : w = x
    · subst w
      simpa [ey] using (hz' y hy ha.symm).symm
    simp only [if_neg ey, if_neg ew]
    exact hf' y (mem_erase.mpr ⟨ey,hy⟩) w (mem_erase.mpr ⟨ew,hw⟩) ha


variable [Fintype V]

/-- Twice the excess d(b-c)-t, where d is the target order minus two. -/
private def excess (d : ℤ) (T : Finset V) : ℤ :=
  d * (2 * arcs G T univ - arcs G T T) - (2*d+2) * T.card

private lemma difference (d : ℤ) (T J : Finset V) (hj : J ⊆ T) :
    excess G d T - excess G d (T \ J) =
      2*d * arcs G J Tᶜ + d * arcs G J J - (2*d+2) * J.card := by
  have h1 := splitLeft G hj univ
  have h2 := splitLeft G hj T
  have h3 := splitRight G hj (T \ J)
  have h4 := splitRight G hj J
  rw [flip G J (T \ J)] at h4
  have h5 : arcs G J Tᶜ + arcs G J T = arcs G J univ := by
    simpa only [compl_eq_univ_sdiff] using splitRight G (subset_univ T) J
  have h6 : ((T \ J).card : ℤ) + J.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hj
  unfold excess
  have he : 2 * arcs G T univ - arcs G T T -
      (2 * arcs G (T \ J) univ - arcs G (T \ J) (T \ J)) =
      2 * arcs G J Tᶜ + arcs G J J := by omega
  linear_combination d * he + (2*d+2) * h6

/-- Lists imposed by a coloring outside the forest. -/
private def avail {n : ℕ} (T : Finset V) (f : V → Fin n) (x : V) : Finset (Fin n) :=
  univ.filter fun z => ∀ y ∈ Tᶜ, G.Adj x y → (cycleGraph n).Adj z (f y)

private lemma lost (m : ℕ) (T : Finset V) (f : V → Fin (2*m+1+2)) (x : V) :
    ((avail G T f x)ᶜ.card : ℤ) ≤
      (2*(m:ℤ)+1) * ∑ y ∈ Tᶜ, if G.Adj x y then (1 : ℤ) else 0 := by
  let P := Tᶜ.filter (G.Adj x)
  let bad := fun y => (near {f y})ᶜ
  have hs : (avail G T f x)ᶜ ⊆ P.biUnion bad := by
    intro z hz
    have h := mem_compl.mp hz
    simp only [avail, mem_filter, mem_univ, true_and] at h
    push Not at h
    obtain ⟨y,hy,hxy,hn⟩ := h
    refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩,mem_compl.mpr ?_⟩
    simpa [near] using (fun h => hn (SimpleGraph.Adj.symm h) : ¬ (cycleGraph _).Adj (f y) z)
  have he (y : V) : (bad y).card ≤ 2*m+1 := by
    rcases grow m {f y} (singleton_nonempty _) with h | h
    · simp [bad,h]
    · dsimp only [bad]
      rw [card_compl, Fintype.card_fin]
      rw [card_singleton] at h
      omega
  have hb : (avail G T f x)ᶜ.card ≤ (2*m+1) * P.card := calc
    _ ≤ (P.biUnion bad).card := card_le_card hs
    _ ≤ ∑ y ∈ P, (bad y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ P, (2*m+1) := sum_le_sum fun y _ => he y
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_boole]
  exact_mod_cast hb

private theorem lift_forest (m : ℕ) (T : Finset V) (hf : Sparse G T)
    (hmin : ∀ U ⊆ T, excess G (2*(m:ℤ)+1) T ≤ excess G (2*(m:ℤ)+1) U)
    (f : V → Fin (2*m+1+2)) (hc : fits G Tᶜ f) :
    Nonempty (G →g cycleGraph (2*m+1+2)) := by
  have hb : budget G m (avail G T f) T := by
    intro J hj
    have hh := hmin (T \ J) sdiff_subset
    have hd := difference G (2*(m:ℤ)+1) T J hj
    have he : (∑ x ∈ J, ((avail G T f x)ᶜ.card : ℤ)) ≤ (2*(m:ℤ)+1) * arcs G J Tᶜ := by
      unfold arcs
      rw [mul_sum]
      exact sum_le_sum fun x _ => lost G m T f x
    linarith
  obtain ⟨g,hl,hg⟩ := list_extension G m T hf _ hb
  refine ⟨⟨fun x => if x ∈ T then g x else f x, ?_⟩⟩
  intro x y ha
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp only [hx,hy, if_true, if_false]
  · exact hg x hx y hy ha
  · exact (mem_filter.mp (hl x hx)).2 y (mem_compl.mpr hy) ha
  · exact ((mem_filter.mp (hl y hy)).2 x (mem_compl.mpr hx) ha.symm).symm
  · exact hc x (mem_compl.mpr hx) y (mem_compl.mpr hy) ha


omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma planar_sub (hp : IsPlanar G) (S : Set V) : IsPlanar (G.induce S) := by
  obtain ⟨p,a,hi,ha,he,hv,hd⟩ := hp
  let i : G.induce S ↪g G := Embedding.induce S
  let e := i.toHom.mapEdgeSet
  refine ⟨p ∘ i, a ∘ e, hi.comp i.injective, fun b => ha (e b), ?_, ?_, ?_⟩
  · intro b
    change Sym2.map (p ∘ i) b.val = s(a (e b) 0, a (e b) 1)
    rw [← Sym2.map_map]
    exact he (e b)
  · exact fun b t ht v => hv (e b) t ht (i v)
  · intro b c hbc
    apply hd (e b) (e c)
    intro h
    exact hbc (Subtype.ext (Sym2.map.injective i.injective (congrArg Subtype.val h)))

/-- Odd girth at least the given threshold. -/
private def LongOdd (r : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), w.IsCycle → Odd w.length → r ≤ w.length

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma odd_sub {r : ℕ} (ho : LongOdd G r) (S : Set V) : LongOdd (G.induce S) r := by
  let i : G.induce S ↪g G := Embedding.induce S
  intro v w hw h
  have hi : Function.Injective i.toHom := i.injective
  simpa using ho _ (w.map i.toHom) (hw.map hi) (by simpa)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma restrict_color {n : ℕ} [NeZero n] (S : Finset V)
    (h : Nonempty (G.induce (S : Set V) →g cycleGraph n)) :
    ∃ f : V → Fin n, fits G S f := by
  obtain ⟨f⟩ := h
  refine ⟨fun x => if hx : x ∈ S then f ⟨x,hx⟩ else 0, ?_⟩
  intro x hx y hy ha
  simp only [dif_pos hx, dif_pos hy]
  exact f.map_rel' (show (G.induce (S : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from ha)

/-- All induced forests have strictly positive excess. -/
private def DenseForests (k : ℕ) : Prop :=
  ∀ T : Finset V, T.Nonempty → Sparse G T → 0 < excess G (2*(k:ℤ)-1) T

/-- A smaller planar image can be colored first and its coloring pulled back. -/
private def MinimalImage (r : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), IsPlanar H → LongOdd H r →
    Nonempty (G →g H) → Fintype.card V ≤ Fintype.card W

/-- Reduced graphs containing a short even cycle. -/
def H1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPlanar G → LongOdd G (4*k+3) → MinimalImage G (4*k+3) → DenseForests G k →
    (∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ Even w.length ∧ w.length ≤ 4*k+2) →
    Nonempty (G →g cycleGraph (2*k+1))

/-- Reduced graphs of ordinary girth at least the odd-girth threshold. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPlanar G → LongOdd G (4*k+3) → MinimalImage G (4*k+3) → DenseForests G k →
    (∀ (v : V) (w : G.Walk v v), w.IsCycle → 4*k+3 ≤ w.length) →
    Nonempty (G →g cycleGraph (2*k+1))

section

private theorem reduce (h1 : H1) (h2 : H2) (m n : ℕ) :
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
    IsPlanar H → LongOdd H (4*(m+1)+3) → Nonempty (H →g cycleGraph (2*m+1+2)) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro W _ H hn hp ho
  have smaller (U : Type) [Fintype U] (F : SimpleGraph U) (hu : Fintype.card U < Fintype.card W)
      (hp' : IsPlanar F) (ho' : LongOdd F (4*(m+1)+3)) :
      Nonempty (F →g cycleGraph (2*m+1+2)) :=
    ih _ (hu.trans_eq hn) U F rfl hp' ho'
  by_cases hmi : MinimalImage H (4*(m+1)+3)
  · by_cases hd : DenseForests H (m+1)
    · rw [show 2*m+1+2 = 2*(m+1)+1 by omega]
      by_cases hs : ∃ v : W, ∃ w : H.Walk v v, w.IsCycle ∧ Even w.length ∧ w.length ≤ 4*(m+1)+2
      · exact h1 _ (by omega) W H hp ho hmi hd hs
      apply h2 _ (by omega) W H hp ho hmi hd
      intro v w hw
      rcases Nat.even_or_odd w.length with he | he
      · by_contra! h
        exact hs ⟨v,w,hw,he,by omega⟩
      exact ho v w hw he
    unfold DenseForests at hd
    push Not at hd
    obtain ⟨R,hr,hfr,her⟩ := hd
    rw [show 2*((↑(m+1 : ℕ)):ℤ)-1 = 2*(m:ℤ)+1 by omega] at her
    let d : ℤ := 2*(m:ℤ)+1
    let C := R.powerset.filter Finset.Nonempty
    have hrC : R ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hr⟩
    obtain ⟨T,ht,hmin⟩ := exists_min_image C (excess H d) ⟨R,hrC⟩
    obtain ⟨htr,hne⟩ := mem_filter.mp ht
    have hf : Sparse H T := fun J hj => hfr J (hj.trans (mem_powerset.mp htr))
    have hm : ∀ U ⊆ T, excess H d T ≤ excess H d U := by
      intro U hu
      rcases U.eq_empty_or_nonempty with rfl | hU
      · have hz : excess H d ∅ = 0 := by simp [excess, arcs]
        rw [hz]
        exact (hmin R hrC).trans her
      exact hmin U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (mem_powerset.mp htr)),hU⟩)
    have hlt : Fintype.card ↥(Tᶜ : Finset W) < Fintype.card W := by
      rw [Fintype.card_coe]
      have := card_pos.mpr hne
      have := T.card_le_univ
      rw [card_compl]
      omega
    obtain ⟨f,hf'⟩ := restrict_color H Tᶜ (smaller _ _ hlt (planar_sub H hp _) (odd_sub H ho _))
    exact lift_forest H m T hf hm f hf'
  unfold MinimalImage at hmi
  push Not at hmi
  obtain ⟨U,hu,F,hp',ho',⟨g⟩,hlt⟩ := hmi
  obtain ⟨f⟩ := smaller U F hlt hp' ho'
  exact ⟨f.comp g⟩

end

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2.H1 := by
  intro h1 h2 k hk W _ H hp ho
  cases k with
  | zero => omega
  | succ m =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
    exact reduce h1 h2 m _ W H rfl hp ho

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1

