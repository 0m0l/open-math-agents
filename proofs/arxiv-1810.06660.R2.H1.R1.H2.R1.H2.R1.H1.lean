import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @para1lel, with the Vizing and König proofs credited below.


/-! Vizing fan proof by @PandaWill, extracted from proofs/wp-1-factorization-conjecture.R2.H1.R1.H1.lean, lines 1238–2067. -/
open Finset
namespace OMA.H1

open SimpleGraph

/-- `c` is a proper edge colouring of `H` (as a pair function) -/
def ProperOn {V α : Type*} (H : SimpleGraph V) (c : V → V → α) : Prop :=
  ∀ v a b, H.Adj v a → H.Adj v b → c v a = c v b → a = b

/-- colour `γ` is missing at `v` -/
def Miss {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (v : V) (γ : α) : Prop :=
  ∀ u, H.Adj v u → c v u ≠ γ

theorem three_ends {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : ∀ v, K.degree v ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K.degree a ≤ 1) (hb : K.degree b ≤ 1) (hc : K.degree c ≤ 1)
    (h1 : K.Reachable a b) (h2 : K.Reachable a c) : False := by
  classical
  let C := K.connectedComponentMk a
  let T := C.toSimpleGraph
  have hT : T.Connected := C.connected_toSimpleGraph
  have hcard := hT.card_vert_le_card_edgeSet_add_one
  have hsum := T.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
  -- degrees in T are at most degrees in K
  have hdeg : ∀ x : C, T.degree x ≤ K.degree x.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) Subtype.val_injective.injOn
    simp only [Finset.mem_coe, mem_neighborFinset] at hu ⊢
    exact hu
  have ha' : a ∈ C := by
    show a ∈ C.supp; simp [C]
  have hb' : b ∈ C := by
    show b ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h1.symm
  have hc' : c ∈ C := by
    show c ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h2.symm
  let A : Finset C := {⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩}
  have hA : A.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hbc (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨hab, hac⟩
  have hle : ∑ x : C, T.degree x ≤ 2 * Fintype.card C - 3 := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ x ∈ A, T.degree x ≤ 3 := by
      have : ∀ x ∈ A, T.degree x ≤ 1 := by
        intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hdeg _).trans ha
        · exact (hdeg _).trans hb
        · exact (hdeg _).trans hc
      have := Finset.sum_le_sum this
      simpa [hA] using this
    have h2 : ∑ x ∈ Aᶜ, T.degree x ≤ 2 * Aᶜ.card := by
      have : ∀ x ∈ Aᶜ, T.degree x ≤ 2 := fun x _ => (hdeg x).trans (hK _)
      have := Finset.sum_le_sum this
      simpa [mul_comm] using this
    have h3 : Aᶜ.card = Fintype.card C - 3 := by
      rw [Finset.card_compl, hA]
    have h4 : 3 ≤ Fintype.card C := by
      rw [← hA]; exact Finset.card_le_univ _
    omega
  have h4 : 3 ≤ Fintype.card C := by
    rw [← hA]; exact Finset.card_le_univ _
  omega

/-- Kempe swap of colours `α, β` on a set `S` closed under `α/β`-coloured edges. -/
theorem kempe_swap {V α : Type*} [DecidableEq α] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α) (S : Set V)
    (hS : ∀ v u, v ∈ S → H.Adj v u → (c v u = a ∨ c v u = b) → u ∈ S) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn H c' ∧
      (∀ v u, v ∉ S → c' v u = c v u) ∧
      (∀ v, v ∉ S → ∀ γ, Miss H c' v γ ↔ Miss H c v γ) ∧
      (∀ v, v ∈ S → ∀ γ, Miss H c' v γ ↔ Miss H c v (Equiv.swap a b γ)) := by
  classical
  let σ := Equiv.swap a b
  let P : V → V → Prop := fun v u => (v ∈ S ∨ u ∈ S) ∧ H.Adj v u ∧ (c v u = a ∨ c v u = b)
  have hP : ∀ v u, P v u ↔ P u v := fun v u => by
    simp only [P, hs v u]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩⟩
  -- for an edge at v ∈ S, P holds iff the colour is a or b
  have hPin : ∀ v u, v ∈ S → H.Adj v u → (P v u ↔ (c v u = a ∨ c v u = b)) := fun v u hv h =>
    ⟨fun h' => h'.2.2, fun h' => ⟨Or.inl hv, h, h'⟩⟩
  have hPout : ∀ v u, v ∉ S → ¬ P v u := by
    rintro v u hv ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1
    · exact hv h1
    · exact hv (hS u v h1 h2.symm (by rw [hs]; exact h3))
  have hσab : ∀ γ, (γ = a ∨ γ = b) ↔ (σ γ = a ∨ σ γ = b) := by
    intro γ
    by_cases h1 : γ = a
    · subst h1; simp [σ]
    by_cases h2 : γ = b
    · subst h2; simp [σ]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  refine ⟨fun v u => if P v u then σ (c v u) else c v u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only
    by_cases h : P x y
    · rw [if_pos h, if_pos ((hP x y).1 h), hs]
    · rw [if_neg h, if_neg (fun h' => h ((hP x y).2 h')), hs]
  · intro v x y hx hy e
    simp only at e
    by_cases hv : v ∈ S
    · by_cases px : P v x <;> by_cases py : P v y
      · rw [if_pos px, if_pos py] at e; exact hp v x y hx hy (σ.injective e)
      · rw [if_pos px, if_neg py] at e
        have h1 := (hPin v x hv hx).1 px
        have h2 : ¬ (c v y = a ∨ c v y = b) := fun h => py ((hPin v y hv hy).2 h)
        exact absurd (e ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_pos py] at e
        have h1 := (hPin v y hv hy).1 py
        have h2 : ¬ (c v x = a ∨ c v x = b) := fun h => px ((hPin v x hv hx).2 h)
        exact absurd (e.symm ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_neg py] at e; exact hp v x y hx hy e
    · rw [if_neg (hPout v x hv), if_neg (hPout v y hv)] at e
      exact hp v x y hx hy e
  · intro v u hv; simp only [if_neg (hPout v u hv)]
  · intro v hv γ
    simp only [Miss, if_neg (hPout v _ hv)]
  · intro v hv γ
    simp only [Miss]
    refine forall_congr' (fun u => imp_congr_right (fun hu => ?_))
    by_cases pu : P v u
    · rw [if_pos pu]
      constructor
      · intro h h'; apply h; rw [h', Equiv.swap_apply_self]
      · intro h h'; apply h; rw [← h']; simp [σ]
    · rw [if_neg pu]
      have hab : ¬ (c v u = a ∨ c v u = b) := fun h => pu ((hPin v u hv hu).2 h)
      push Not at hab
      constructor
      · intro h h'
        apply h
        rw [h']
        by_cases h1 : γ = a
        · subst h1; exact absurd (by rw [h']; simp) hab.2
        by_cases h2 : γ = b
        · subst h2; exact absurd (by rw [h']; simp) hab.1
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro h h'
        apply h
        rw [← h', Equiv.swap_apply_of_ne_of_ne hab.1 hab.2]

end OMA.H1
-- ===== VFan =====
-- depends on LemmasKempe.lean (ProperOn, Miss); assembled by build_all.sh
/-!
Vizing fans: shifting a fan, adding an edge with a commonly missing colour.
-/
namespace OMA.H1

open SimpleGraph

lemma ProperOn.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} (h : ProperOn G c)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : ProperOn G' c :=
  fun v a b ha hb e => h v a b (hle _ _ ha) (hle _ _ hb) e

lemma Miss.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} {v : V} {γ : α}
    (h : Miss G c v γ) (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Miss G' c v γ :=
  fun u hu => h u (hle _ _ hu)

/-- a vertex of degree `< D` misses one of `D` colours -/
lemma exists_miss_of_degree_lt {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (c : V → V → Fin D) (v : V) (hv : H.degree v < D) :
    ∃ γ, Miss H c v γ := by
  classical
  by_contra h0
  have h : ∀ γ, ∃ u, H.Adj v u ∧ c v u = γ := by
    intro γ
    by_contra hc
    push Not at hc
    exact h0 ⟨γ, hc⟩
  have hsub : (Finset.univ : Finset (Fin D)) ⊆ (H.neighborFinset v).image (c v) := by
    intro γ _
    obtain ⟨u, hu, e⟩ := h γ
    exact Finset.mem_image.2 ⟨u, (mem_neighborFinset _ _ _).2 hu, e⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at this
  omega

/-- add an edge `uv` coloured with a colour missing at both ends -/
lemma add_edge_coloring {V α : Type*} [DecidableEq V] (G : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn G c) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (γ : α) (hu : Miss G c u γ) (hv : Miss G c v γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (G ⊔ edge u v) c' ∧
      (∀ x y, G.Adj x y → c' x y = c x y) := by
  classical
  let P : V → V → Prop := fun a b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  refine ⟨fun a b => if P a b then γ else c a b, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : P x y
    · have h' : P y x := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
      simp only [if_pos h, if_pos h']
    · have h' : ¬ P y x := fun h' => h (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P])
      simp only [if_neg h, if_neg h', hs]
  · intro x a b ha hb e
    simp only [sup_adj, edge_adj] at ha hb
    simp only at e
    -- P x a iff edge is the new one
    have hPa : P x a ↔ ¬ G.Adj x a := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases ha with ha | ha
        · exact absurd ha h
        · exact ha.1
    have hPb : P x b ↔ ¬ G.Adj x b := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases hb with hb | hb
        · exact absurd hb h
        · exact hb.1
    by_cases pa : P x a <;> by_cases pb : P x b
    · rcases pa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases pb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h2, h4]
      · exact absurd (h1.symm.trans h3) hne
      · exact absurd (h3.symm.trans h1) hne
      · rw [h2, h4]
    · rw [if_pos pa, if_neg pb] at e
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      rcases pa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e.symm (hu b hxb)
      · exact absurd e.symm (hv b hxb)
    · rw [if_neg pa, if_pos pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      rcases pb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e (hu a hxa)
      · exact absurd e (hv a hxa)
    · rw [if_neg pa, if_neg pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      exact hp x a b hxa hxb e
  · intro x y h
    have : ¬ P x y := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj h
      · exact hnadj h.symm
    simp only [if_neg this]

/-- data of a fan at `w` starting at the uncoloured neighbour `y` -/
structure IsFan {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (w y : V) (f : ℕ → V) (j : ℕ) :
    Prop where
  zero : f 0 = y
  adj : ∀ i, 1 ≤ i → i ≤ j → H.Adj w (f i)
  inj : ∀ i i', i ≤ j → i' ≤ j → f i = f i' → i = i'
  miss : ∀ i, 1 ≤ i → i ≤ j → Miss H c (f (i - 1)) (c w (f i))

lemma IsFan.init {V α : Type*} {H : SimpleGraph V} {c : V → V → α} {w y : V} {f : ℕ → V} {j : ℕ}
    (hf : IsFan H c w y f j) {i : ℕ} (hi : i ≤ j) : IsFan H c w y f i :=
  ⟨hf.zero, fun k h1 h2 => hf.adj k h1 (h2.trans hi), fun k k' h1 h2 e => hf.inj k k' (h1.trans hi)
    (h2.trans hi) e, fun k h1 h2 => hf.miss k h1 (h2.trans hi)⟩

/-- shifting a fan: recolour `w f_i` with the old colour of `w f_{i+1}` (i < j); the edge `w f_j`
becomes uncoloured. -/
theorem shift_open {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' ∧
      (∀ γ, Miss H c w γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' w γ) ∧
      (∀ γ, Miss H c (f j) γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' (f j) γ) := by
  classical
  have hfw : ∀ i, i ≤ j → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  let inF : V → Prop := fun b => ∃ i, i ≤ j ∧ f i = b
  let idx : V → ℕ := fun b => if h : inF b then Nat.find h else 0
  have hidx : ∀ i, i ≤ j → idx (f i) = i := by
    intro i hi
    have h : inF (f i) := ⟨i, hi, rfl⟩
    simp only [idx, dif_pos h]
    have := Nat.find_spec h
    exact hf.inj _ _ this.1 hi this.2
  have hfidx : ∀ b, inF b → f (idx b) = b ∧ idx b ≤ j := by
    intro b h
    simp only [idx, dif_pos h]
    exact ⟨(Nat.find_spec h).2, (Nat.find_spec h).1⟩
  let nc : V → α := fun b => c w (f (idx b + 1))
  let c' : V → V → α := fun a b =>
    if a = w ∧ inF b then nc b else if b = w ∧ inF a then nc a else c a b
  -- G'-adjacency
  let G' := (H ⊔ edge w y).deleteEdges {s(w, f j)}
  have hG' : ∀ a b, G'.Adj a b ↔ (H.Adj a b ∨ ((a = w ∧ b = y) ∨ (a = y ∧ b = w))) ∧
      ¬ ((a = w ∧ b = f j) ∨ (a = f j ∧ b = w)) := by
    intro a b
    simp only [G', deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
  have hyF : inF y := ⟨0, Nat.zero_le _, hf.zero⟩
  -- G' neighbours of v ≠ w which are not w are H-neighbours
  have hHadj : ∀ a b, G'.Adj a b → a ≠ w → b ≠ w → H.Adj a b := by
    intro a b h ha hb
    rcases ((hG' a b).1 h).1 with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h
    · exact absurd rfl ha
    · exact absurd rfl hb
  -- neighbours of w in G'
  have hwnb : ∀ x, G'.Adj w x → (inF x ∧ idx x < j) ∨ (¬ inF x ∧ H.Adj w x) := by
    intro x h
    obtain ⟨h1, h2⟩ := (hG' w x).1 h
    by_cases hx : inF x
    · left
      refine ⟨hx, ?_⟩
      obtain ⟨e1, e2⟩ := hfidx x hx
      rcases lt_or_eq_of_le e2 with h3 | h3
      · exact h3
      · exact absurd (Or.inl ⟨rfl, by rw [← e1, h3]⟩) h2
    · right
      refine ⟨hx, ?_⟩
      rcases h1 with h1 | ⟨-, rfl⟩ | ⟨h3, -⟩
      · exact h1
      · exact absurd hyF hx
      · exact absurd h3 hne
  have hnc_adj : ∀ x, inF x → idx x < j → H.Adj w (f (idx x + 1)) := fun x hx h =>
    hf.adj _ (by omega) (by omega)
  have hwF : ¬ inF w := fun ⟨i, hi, h⟩ => hfw i hi h
  have hc'w : ∀ x, c' w x = if inF x then nc x else c w x := by
    intro x
    by_cases hx : inF x
    · simp only [c', hx, true_and, if_true]
    · simp only [c', hx, hwF, and_false, if_false]
  have hc'v : ∀ v x, v ≠ w → x ≠ w → c' v x = c v x := by
    intro v x hv hx; simp [c', hv, hx]
  have hc'vw : ∀ v, v ≠ w → c' v w = if inF v then nc v else c v w := by
    intro v hv
    by_cases h : inF v <;> simp [c', hv, h]
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases ha : a = w <;> by_cases hb : b = w
    · subst ha; subst hb; rfl
    · subst ha; rw [hc'w, hc'vw b hb, hs a b]
    · subst hb; rw [hc'w, hc'vw a ha, hs a b]
    · rw [hc'v a b ha hb, hc'v b a hb ha, hs]
  · intro v a b ha hb e
    by_cases hv : v = w
    · subst hv
      rw [hc'w, hc'w] at e
      rcases hwnb a ha with ⟨fa, ia⟩ | ⟨fa, ha'⟩ <;> rcases hwnb b hb with ⟨fb, ib⟩ | ⟨fb, hb'⟩
      · rw [if_pos fa, if_pos fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) (hnc_adj b fb ib) e
        have := hf.inj _ _ (by omega) (by omega) this
        rw [← (hfidx a fa).1, ← (hfidx b fb).1]; congr 1; omega
      · rw [if_pos fa, if_neg fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) hb' e
        exact absurd ⟨_, by omega, this⟩ fb
      · rw [if_neg fa, if_pos fb] at e
        have := hp _ _ _ ha' (hnc_adj b fb ib) e
        exact absurd ⟨_, by omega, this.symm⟩ fa
      · rw [if_neg fa, if_neg fb] at e
        exact hp _ _ _ ha' hb' e
    · have hcol : ∀ x, G'.Adj v x → x ≠ w → c' v x = c v x ∧ H.Adj v x := fun x hx hxw =>
        ⟨hc'v v x hv hxw, hHadj v x hx hv hxw⟩
      by_cases haw : a = w <;> by_cases hbw : b = w
      · rw [haw, hbw]
      · -- edge v w and edge v b
        subst haw
        obtain ⟨e1, e2⟩ := hcol b hb hbw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v a).1 ha
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e.symm (hm b e2)
        · rw [if_neg hvF] at e
          have hva : H.Adj v a := by
            rcases ((hG' v a).1 ha).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ hva e2 e
      · subst hbw
        obtain ⟨e1, e2⟩ := hcol a ha haw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v b).1 hb
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e (hm a e2)
        · rw [if_neg hvF] at e
          have hvb : H.Adj v b := by
            rcases ((hG' v b).1 hb).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ e2 hvb e
      · obtain ⟨e1, e2⟩ := hcol a ha haw
        obtain ⟨e3, e4⟩ := hcol b hb hbw
        rw [e1, e3] at e
        exact hp _ _ _ e2 e4 e
  · intro γ hγ x hx
    rw [hc'w]
    rcases hwnb x hx with ⟨fx, ix⟩ | ⟨fx, hx'⟩
    · rw [if_pos fx]; exact hγ _ (hnc_adj x fx ix)
    · rw [if_neg fx]; exact hγ _ hx'
  · intro γ hγ x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact ((hG' _ _).1 hx).2 (Or.inr ⟨rfl, rfl⟩)
    rw [hc'v _ _ (hfw j le_rfl) hxw]
    exact hγ x (hHadj _ _ hx (hfw j le_rfl) hxw)

/-- shifting a fan and colouring the last edge with a colour missing at `w` and at `f j` -/
theorem shift_close {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) (γ : α) (hw : Miss H c w γ)
    (hj : Miss H c (f j) γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c' := by
  classical
  obtain ⟨c1, hs1, hp1, hw1, hj1⟩ := shift_open H c hs hp hwy hne hf
  have hfw : f j ≠ w := by
    intro h
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj j hpos le_rfl)
  obtain ⟨c2, hs2, hp2, -⟩ := add_edge_coloring _ c1 hs1 hp1 (Ne.symm hfw)
    (by simp [deleteEdges_adj]) γ (hw1 γ hw) (hj1 γ hj)
  refine ⟨c2, hs2, hp2.mono ?_⟩
  intro a b h
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h ⊢
  by_cases hab : (a = w ∧ b = f j) ∨ (a = f j ∧ b = w)
  · right
    refine ⟨hab, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Ne.symm hfw
    · exact hfw
  · left
    refine ⟨?_, hab⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h

end OMA.H1
-- ===== VVizing =====
-- depends on LemmasKempe.lean, LemmasFan.lean, LemmasDelete.lean; assembled by build_all.sh
/-!
Vizing's fan argument (Chetwynd–Hilton 1989, Lemma 1, edge form): if all degrees are `≤ D`,
`wy` is an edge and `w` has at most one neighbour of degree `D`, then a `D`-edge-colouring of
`G - wy` gives a `D`-edge-colouring of `G`.
-/
namespace OMA.H1

open SimpleGraph

/-- the `a/β`-subgraph of a pair colouring -/
def twoColGraph {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (a b : α) : SimpleGraph V where
  Adj p q := H.Adj p q ∧ (c p q = a ∨ c p q = b)
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [hs]; exact h.2⟩⟩
  loopless := ⟨fun p h => H.loopless.irrefl p h.1⟩

lemma twoColGraph_degree_le_one {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) (hv : Miss H c v a ∨ Miss H c v b) :
    (twoColGraph H c hs a b).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro p hp' q hq
  rw [mem_neighborFinset] at hp' hq
  simp only [twoColGraph] at hp' hq
  rcases hv with hv | hv
  · have e1 : c v p = b := hp'.2.resolve_left (hv p hp'.1)
    have e2 : c v q = b := hq.2.resolve_left (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)
  · have e1 : c v p = a := hp'.2.resolve_right (hv p hp'.1)
    have e2 : c v q = a := hq.2.resolve_right (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)

lemma twoColGraph_degree_le_two {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) :
    (twoColGraph H c hs a b).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (twoColGraph H c hs a b).neighborFinset v ⊆
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)) ∪
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)) := by
    intro p hp'
    rw [mem_neighborFinset] at hp'
    simp only [twoColGraph] at hp'
    rcases hp'.2 with h | h <;> simp [hp'.1, h]
  have h1 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have h2 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma fan_bound {V α : Type*} [Fintype V] {H : SimpleGraph V} {c : V → V → α} {w y : V}
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) : j < Fintype.card V := by
  classical
  have : (Finset.range (j + 1)).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
      (fun i hi i' hi' e => hf.inj i i' (by simp at hi; omega) (by simp at hi'; omega) e)
  simp at this; omega

/-- Vizing's fan lemma with (at most) one "bad" neighbour `z` of `w` that may miss no colour.
Either the colouring extends to `wy`, or `z` is a neighbour of `w` and after a fan shift the
uncoloured edge is `wz`. -/
theorem fan_lemma {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y z : V}
    (hwy : ¬ H.Adj w y) (hne : w ≠ y) (a : α) (ha : Miss H c w a)
    (hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ) :
    (∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c') ∨
    (H.Adj w z ∧ ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, z)}) c') := by
  classical
  let P : ℕ → Prop := fun j => ∃ f, IsFan H c w y f j ∧ ∀ i, 1 ≤ i → i ≤ j → f i ≠ z
  have hP0 : P 0 := ⟨fun _ => y, ⟨rfl, fun i h1 h2 => by omega, fun i i' h1 h2 _ => by omega,
    fun i h1 h2 => by omega⟩, fun i h1 h2 => by omega⟩
  let K := Nat.findGreatest P (Fintype.card V)
  have hPK : P K := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ P (K + 1) := by
    intro h
    obtain ⟨f, hf, hfz'⟩ := h
    have hb := fan_bound hf
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self K) (by omega) ⟨f, hf, hfz'⟩
  obtain ⟨f, hf, hfz⟩ := hPK
  have hfw : ∀ i, i ≤ K → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  -- case 1: some fan vertex misses a
  by_cases h1 : ∃ i, i ≤ K ∧ Miss H c (f i) a
  · obtain ⟨i, hi, hm⟩ := h1
    exact Or.inl (shift_close H c hs hp hwy hne (hf.init hi) a ha hm)
  push Not at h1
  obtain ⟨β, hβ⟩ : ∃ β, Miss H c (f K) β := by
    apply hmiss
    rcases Nat.eq_zero_or_pos K with h | h
    · left; rw [h, hf.zero]
    · right; exact ⟨hf.adj K h le_rfl, hfz K h le_rfl⟩
  -- case 2: β missing at w
  by_cases h2 : Miss H c w β
  · exact Or.inl (shift_close H c hs hp hwy hne hf β h2 hβ)
  obtain ⟨u, hu, hcu⟩ : ∃ u, H.Adj w u ∧ c w u = β := by
    by_contra h; push Not at h; exact h2 h
  -- extending the fan by u
  have hext : (∀ i, i ≤ K → f i ≠ u) →
      IsFan H c w y (fun i => if i = K + 1 then u else f i) (K + 1) := by
    intro hfu
    refine ⟨by simp [hf.zero], fun i h1 h2 => ?_, fun i i' h1 h2 e => ?_, fun i h1 h2 => ?_⟩
    · by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact hu
      · simp only [hi, if_false]; exact hf.adj i h1 (by omega)
    · by_cases hi : i = K + 1 <;> by_cases hi' : i' = K + 1
      · omega
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e.symm (hfu i' (by omega))
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e (hfu i (by omega))
      · simp only [hi, hi', if_false] at e; exact hf.inj i i' (by omega) (by omega) e
    · by_cases hi : i = K + 1
      · subst hi
        simp only [if_true, Nat.add_sub_cancel, show K ≠ K + 1 by omega, if_false, hcu]
        exact hβ
      · have : i - 1 ≠ K + 1 := by omega
        simp only [hi, this, if_false]
        exact hf.miss i h1 (by omega)
  by_cases hfu : ∀ i, i ≤ K → f i ≠ u
  · by_cases huz : u = z
    · -- case 3: the bad vertex
      subst huz
      right
      refine ⟨hu, ?_⟩
      obtain ⟨c', hs', hp', -⟩ := shift_open H c hs hp hwy hne (hext hfu)
      exact ⟨c', hs', by simpa using hp'⟩
    · -- case 5: the fan was not maximal
      exfalso
      apply hmax
      refine ⟨_, hext hfu, fun i h1 h2 => ?_⟩
      by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact huz
      · simp only [hi, if_false]; exact hfz i h1 (by omega)
  -- case 4: u = f j is in the fan: Kempe chain
  push Not at hfu
  obtain ⟨j, hjK, hju⟩ := hfu
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hf.zero] at hju; exact absurd (hju ▸ hu) hwy
    · exact h
  have hab : a ≠ β := fun h => ha u hu (hcu.trans h.symm)
  have hmj : Miss H c (f (j - 1)) β := by rw [← hcu, ← hju]; exact hf.miss j hj1 hjK
  let Kg := twoColGraph H c hs a β
  have hKdeg := twoColGraph_degree_le_two H c hs hp a β
  have hdw : Kg.degree w ≤ 1 := twoColGraph_degree_le_one H c hs hp a β w (Or.inl ha)
  have hdj : Kg.degree (f (j - 1)) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hmj)
  have hdK : Kg.degree (f K) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hβ)
  have hne1 : w ≠ f (j - 1) := fun h => hfw (j - 1) (by omega) h.symm
  have hne2 : w ≠ f K := fun h => hfw K le_rfl h.symm
  have hne3 : f (j - 1) ≠ f K := fun h => by have := hf.inj _ _ (by omega) le_rfl h; omega
  -- closedness of reachability sets
  have hclosed : ∀ x : V, ∀ v u, v ∈ {v | Kg.Reachable x v} → H.Adj v u → (c v u = a ∨ c v u = β) →
      u ∈ {v | Kg.Reachable x v} := by
    intro x v u hv h1 h2
    exact Reachable.trans hv (Adj.reachable (show Kg.Adj v u from ⟨h1, h2⟩))
  -- colours of fan edges other than j avoid a and β
  have hcol : ∀ i, 1 ≤ i → i ≤ K → i ≠ j → c w (f i) ≠ a ∧ c w (f i) ≠ β := by
    intro i h1 h2 hij
    refine ⟨ha _ (hf.adj i h1 h2), fun e => hij ?_⟩
    have := hp w _ _ (hf.adj i h1 h2) hu (e.trans hcu.symm)
    exact hf.inj i j h2 hjK (this.trans hju.symm)
  left
  by_cases hr : Kg.Reachable w (f (j - 1))
  · -- swap the chain at f K
    have hr2 : ¬ Kg.Reachable w (f K) := fun h =>
      three_ends Kg hKdeg hne1 hne2 hne3 hdw hdj hdK hr h
    let S := {v | Kg.Reachable (f K) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f K))
    have hwS : w ∉ S := fun h => hr2 h.symm
    have hjS : f (j - 1) ∉ S := fun h => hr2 (hr.trans h.symm)
    have hKS : f K ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f K := by
      refine ⟨hf.zero, hf.adj, hf.inj, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      by_cases hij : i = j
      · subst hij; exact (hmo _ hjS _).2 (hf.miss i h1 h2)
      · obtain ⟨n1, n2⟩ := hcol i h1 h2 hij
        by_cases hS : f (i - 1) ∈ S
        · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 h2
        · exact (hmo _ hS _).2 (hf.miss i h1 h2)
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hKS, Equiv.swap_apply_left]; exact hβ
  · -- swap the chain at f (j - 1)
    let S := {v | Kg.Reachable (f (j - 1)) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f (j - 1)))
    have hwS : w ∉ S := fun h => hr h.symm
    have hjS : f (j - 1) ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f (j - 1) := by
      refine ⟨hf.zero, fun i h1 h2 => hf.adj i h1 (by omega),
        fun i i' h1 h2 e => hf.inj i i' (by omega) (by omega) e, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      obtain ⟨n1, n2⟩ := hcol i h1 (by omega) (by omega)
      by_cases hS : f (i - 1) ∈ S
      · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 (by omega)
      · exact (hmo _ hS _).2 (hf.miss i h1 (by omega))
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hjS, Equiv.swap_apply_left]; exact hmj

end OMA.H1
-- ===== VPivot =====
-- depends on LemmasKempe, LemmasFan, LemmasVizing; assembled by build_all.sh
/-!
Graph-level forms of the fan lemma (CH Lemma 1) and the sequential edge-adding lemma.
`Colorable D G` : `G` has a proper `D`-edge-colouring, as a symmetric pair function.
-/
namespace OMA.H1

open SimpleGraph

def Colorable {V : Type*} (D : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin D, (∀ x y, c x y = c y x) ∧ ProperOn G c

lemma Colorable.mono {V : Type*} {D : ℕ} {G G' : SimpleGraph V} (h : Colorable D G)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Colorable D G' :=
  let ⟨c, hs, hp⟩ := h; ⟨c, hs, hp.mono hle⟩

lemma degree_le_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) (v : V) :
    G'.degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun u hu => by
    rw [mem_neighborFinset] at hu ⊢; exact hle _ _ hu)

lemma degree_lt_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) {v u : V} (h1 : G.Adj v u)
    (h2 : ¬ G'.Adj v u) : G'.degree v < G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨fun x hx => by rw [mem_neighborFinset] at hx ⊢; exact hle _ _ hx,
    fun h => h2 ?_⟩
  have := h ((mem_neighborFinset _ _ _).2 h1)
  rwa [mem_neighborFinset] at this

/-- CH Lemma 1 (edge form) / Vizing fan argument. -/
theorem colorable_of_pivot {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {w y : V} (hwy : G.Adj w y)
    (hstar : ∀ a b, G.Adj w a → G.Adj w b → G.degree a = D → G.degree b = D → a = b)
    (hC : Colorable D (G.deleteEdges {s(w, y)})) : Colorable D G := by
  classical
  obtain ⟨c, hs, hp⟩ := hC
  set H := G.deleteEdges {s(w, y)}
  have hHG : ∀ a b, H.Adj a b → G.Adj a b := fun a b h => h.1
  have hne : w ≠ y := G.ne_of_adj hwy
  have hHwy : ¬ H.Adj w y := by simp [H]
  have hback : ∀ (H' : SimpleGraph V) (x : V), (∀ a b, G.Adj a b → ¬ (s(a, b) = s(w, x)) →
      H'.Adj a b) → G.Adj w x → ∀ a b, G.Adj a b → (H' ⊔ edge w x).Adj a b := by
    intro H' x h hx a b hab
    by_cases e : s(a, b) = s(w, x)
    · right
      rw [edge_adj]
      refine ⟨?_, G.ne_of_adj hab⟩
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · left; exact h a b hab e
  have hdw : H.degree w < D := (degree_lt_of_sub hHG hwy hHwy).trans_le (hD w)
  have hdy : H.degree y < D := (degree_lt_of_sub hHG hwy.symm (fun h => hHwy h.symm)).trans_le (hD y)
  obtain ⟨a, ha⟩ := exists_miss_of_degree_lt H c w hdw
  by_cases hz : ∃ z, G.Adj w z ∧ z ≠ y ∧ G.degree z = D
  · obtain ⟨z, hwz, hzy, hzD⟩ := hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        have : G.degree v ≠ D := fun e => h2 (hstar v z (hHG _ _ h1) hwz e hzD)
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) this)
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨-, c', hs', hp'⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · -- the uncoloured edge is now wz
      set H' := (H ⊔ edge w y).deleteEdges {s(w, z)}
      let _ : DecidableRel H'.Adj := Classical.decRel _
      have hH'adj : ∀ a b, H'.Adj a b ↔ G.Adj a b ∧ ¬ s(a, b) = s(w, z) := by
        intro a b
        simp only [H', H, deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
          · exact ⟨h1.1, h2⟩
          · refine ⟨?_, h2⟩
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwy
            · exact hwy.symm
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases e : s(a, b) = s(w, y)
          · right
            refine ⟨?_, G.ne_of_adj h1⟩
            rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl ⟨e1, e2⟩
            · exact Or.inr ⟨e1, e2⟩
          · exact Or.inl ⟨h1, e⟩
      have hH'G : ∀ a b, H'.Adj a b → G.Adj a b := fun a b h => ((hH'adj a b).1 h).1
      have hH'wz : ¬ H'.Adj w z := fun h => ((hH'adj w z).1 h).2 rfl
      have hwz' : w ≠ z := G.ne_of_adj hwz
      have hdw' : H'.degree w < D := (degree_lt_of_sub hH'G hwz hH'wz).trans_le (hD w)
      have hdz' : H'.degree z < D :=
        (degree_lt_of_sub hH'G hwz.symm (fun h => hH'wz h.symm)).trans_le (hD z)
      obtain ⟨a', ha'⟩ := exists_miss_of_degree_lt H' c' w hdw'
      have hmiss' : ∀ v, (v = z ∨ (H'.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H' c' v γ := by
        rintro v (rfl | ⟨h1, h2⟩)
        · exact exists_miss_of_degree_lt H' c' v hdz'
        · apply exists_miss_of_degree_lt H' c' v
          have : G.degree v ≠ D := fun e => h2 (hstar v z (hH'G _ _ h1) hwz e hzD)
          exact (degree_le_of_sub hH'G v).trans_lt (lt_of_le_of_ne (hD v) this)
      rcases fan_lemma H' c' hs' hp' hH'wz hwz' a' ha' hmiss' with ⟨c'', hs'', hp''⟩ | ⟨h, -⟩
      · exact ⟨c'', hs'', hp''.mono (hback H' z (fun a b h e => (hH'adj a b).2 ⟨h, e⟩) hwz)⟩
      · exact absurd h hH'wz
  · push Not at hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ y)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) (hz v (hHG _ _ h1) h2))
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨h, -⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · exact absurd h hHwy

end OMA.H1
-- ===== VThm =====

namespace OMA.H1

open SimpleGraph

/-- Vizing's theorem: maximum degree `≤ D` ⇒ proper `(D+1)`-edge-colouring. -/
theorem vizing {V : Type*} [Fintype V] [DecidableEq V] (D : ℕ) :
    ∀ m (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = m →
      (∀ v, G.degree v ≤ D) → Colorable (D + 1) G := by
  intro m
  induction m with
  | zero =>
    intro G _ hm _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun v a b ha _ _ => ?_⟩
    have : s(v, a) ∈ G.edgeFinset := by simpa using ha
    rw [Finset.card_eq_zero.1 hm] at this
    exact absurd this (Finset.notMem_empty _)
  | succ m ih =>
    intro G _ hm hD
    classical
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < G.edgeFinset.card)
    induction e using Sym2.ind with
    | _ w y =>
    have hwy : G.Adj w y := by simpa using he
    set G' := G.deleteEdges {s(w, y)}
    have hm' : G'.edgeFinset.card = m := by
      have : G'.edgeFinset = G.edgeFinset.erase s(w, y) := by
        ext e; simp [G', Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem he, hm]; rfl
    have hD' : ∀ v, G'.degree v ≤ D := fun v =>
      (degree_le_of_sub (G := G) (G' := G') (fun a b (h : G'.Adj a b) => h.1) v).trans (hD v)
    have hC := ih G' hm' hD'
    exact colorable_of_pivot G (fun v => (hD v).trans (Nat.le_succ D)) hwy
      (fun a b _ _ ha _ => absurd ha (by have := hD a; omega)) hC

end OMA.H1


namespace DenseCutColor

open Finset
open scoped Classical

-- Extracted from proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H3.lean:22–348.
private lemma exists_walk_of_reflTransGen {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapCol_inj {D : ℕ} (γ₁ γ₂ : Fin D) :
    Function.Injective (fun γ : Fin D => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ) := by
  intro x y hxy
  by_cases hx1 : x = γ₁ <;> by_cases hx2 : x = γ₂ <;>
    by_cases hy1 : y = γ₁ <;> by_cases hy2 : y = γ₂ <;> simp_all

private lemma ite_swapCol_eq {D : ℕ} (γ₁ γ₂ x : Fin D) :
    (if x = γ₁ ∨ x = γ₂ then (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) else x) =
    (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) := by
  by_cases h1 : x = γ₁ <;> by_cases h2 : x = γ₂ <;> simp [h1, h2]

/-- König's edge-coloring theorem for finite bipartite graphs: if every vertex on each side has
degree at most `D`, then the edge set `E ⊆ α × β` admits a proper `D`-edge-coloring. -/
theorem bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  | @insert ab E' hab ih =>
    rcases ab with ⟨a, b⟩
    have hL' : ∀ x : α, (E'.filter (fun e => e.1 = x)).card ≤ D := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hL x)
    have hR' : ∀ y : β, (E'.filter (fun e => e.2 = y)).card ≤ D := fun y =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hR y)
    obtain ⟨c', hcL', hcR'⟩ := ih hL' hR'
    let cfn : α × β → Option (Fin D) := fun e => if h : e ∈ E' then some (c' ⟨e, h⟩) else none
    have hcfn_L : ∀ x y₁ y₂ γ, cfn (x, y₁) = some γ → cfn (x, y₂) = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x, y₁), m₁⟩ = c' ⟨(x, y₂), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcL' ⟨(x, y₁), m₁⟩ ⟨(x, y₂), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.2) h)) rfl heq
    have hcfn_R : ∀ x₁ x₂ y γ, cfn (x₁, y) = some γ → cfn (x₂, y) = some γ → x₁ = x₂ := by
      intro x₁ x₂ y γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x₁, y), m₁⟩ = c' ⟨(x₂, y), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcR' ⟨(x₁, y), m₁⟩ ⟨(x₂, y), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.1) h)) rfl heq
    have hlt_a : (E'.filter (fun e => e.1 = a)).card < D := by
      have h1 := hL a
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hlt_b : (E'.filter (fun e => e.2 = b)).card < D := by
      have h1 := hR b
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    -- Find a free color γ₁ at a
    have hex_γ₁ : ∃ γ₁ : Fin D, ∀ y : β, cfn (a, y) ≠ some γ₁ := by
      let usedA : Finset (Fin D) := (E'.filter (fun e => e.1 = a)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedA.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_a
      obtain ⟨γ₁, _, hγ₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₁, fun y hy => hγ₁ ?_⟩
      dsimp only [cfn] at hy
      split_ifs at hy with hm
      rw [Finset.mem_image]
      refine ⟨⟨(a, y), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hy⟩
    -- Find a free color γ₂ at b
    have hex_γ₂ : ∃ γ₂ : Fin D, ∀ x : α, cfn (x, b) ≠ some γ₂ := by
      let usedB : Finset (Fin D) := (E'.filter (fun e => e.2 = b)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedB.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_b
      obtain ⟨γ₂, _, hγ₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₂, fun x hx => hγ₂ ?_⟩
      dsimp only [cfn] at hx
      split_ifs at hx with hm
      rw [Finset.mem_image]
      refine ⟨⟨(x, b), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hx⟩
    obtain ⟨γ₁, hγ₁⟩ := hex_γ₁
    obtain ⟨γ₂, hγ₂⟩ := hex_γ₂
    -- Swap γ₁ and γ₂ on the (γ₁, γ₂)-component of Sum.inr b
    let Hstep : (α ⊕ β) → (α ⊕ β) → Prop := fun u v =>
      match u, v with
      | Sum.inl x, Sum.inr y => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | Sum.inr y, Sum.inl x => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | _, _ => False
    have hHsymm : ∀ u v, Hstep u v → Hstep v u := by
      rintro (x | y) (x' | y') h <;> exact h
    let Reach : α ⊕ β → Prop := Relation.ReflTransGen Hstep (Sum.inr b)
    have hnot_reach_a : γ₁ ≠ γ₂ → ¬ Reach (Sum.inl a) := by
      intro hne hreach
      have hex : ∃ k : ℕ, ∃ p : ℕ → α ⊕ β, p 0 = Sum.inr b ∧ p k = Sum.inl a ∧
          ∀ i < k, Hstep (p i) (p (i + 1)) := exists_walk_of_reflTransGen hreach
      let k := Nat.find hex
      obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ k → p (i + 2) ≠ p i := by
        intro i hi heq
        have hlt : k - 2 < k := by omega
        apply Nat.find_min hex hlt
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), ?_, ?_, ?_⟩
        · simp [hp0]
        · dsimp only
          split_ifs with hji
          · have hki : k - 2 = i := by omega
            have hk2 : i + 2 = k := by omega
            rw [hki, ← heq, hk2, hpk]
          · have : k - 2 + 2 = k := by omega
            rw [this, hpk]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]
              exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]
              exact hp (j + 2) (by omega)
      -- Alternating parity and color invariant along the minimal walk p
      have hinv : ∀ i ≤ k,
          (i % 2 = 0 → (∃ y, p i = Sum.inr y) ∧
            ∀ (hi : 0 < i), ∃ x y, p (i - 1) = Sum.inl x ∧ p i = Sum.inr y ∧ cfn (x, y) = some γ₂) ∧
          (i % 2 = 1 → (∃ x, p i = Sum.inl x) ∧
            ∃ x y, p (i - 1) = Sum.inr y ∧ p i = Sum.inl x ∧ cfn (x, y) = some γ₁) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun _ => ⟨⟨b, hp0⟩, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩, fun h1 => by omega⟩
        | succ i ihi =>
          intro hik
          obtain ⟨heven, hodd⟩ := ihi (by omega)
          have hstep := hp i (by omega)
          constructor
          · intro hmod
            have hodd_i : i % 2 = 1 := by omega
            obtain ⟨⟨x, hpx⟩, x₀, y₀, hpim, hpx₀, hcol_in⟩ := hodd hodd_i
            have hx_eq : x₀ = x := Sum.inl.inj (hpx₀.symm.trans hpx)
            subst x₀
            rw [hpx] at hstep
            cases hpi1 : p (i + 1) with
            | inl x' => rw [hpi1] at hstep; exact hstep.elim
            | inr y =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₂ := by
                rcases hstep with h1 | h2
                · exfalso
                  have hy_eq : y = y₀ := hcfn_L x y y₀ γ₁ h1 hcol_in
                  have hback : p (i - 1 + 2) = p (i - 1) := by
                    have : i - 1 + 2 = i + 1 := by omega
                    rw [this, hpi1, hpim, hy_eq]
                  exact hnoback (i - 1) (by omega) hback
                · exact h2
              exact ⟨⟨y, rfl⟩, fun _ => ⟨x, y, by simpa using hpx, rfl, hcol_out⟩⟩
          · intro hmod
            have heven_i : i % 2 = 0 := by omega
            obtain ⟨⟨y, hpy⟩, hprev⟩ := heven heven_i
            rw [hpy] at hstep
            cases hpi1 : p (i + 1) with
            | inr y' => rw [hpi1] at hstep; exact hstep.elim
            | inl x =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₁ := by
                rcases hstep with h1 | h2
                · exact h1
                · exfalso
                  rcases i with _ | i'
                  · have hyb : y = b := Sum.inr.inj (hpy.symm.trans hp0)
                    subst hyb
                    exact hγ₂ x h2
                  · obtain ⟨x₀, y₀, hpim, hpy₀, hcol_in⟩ := hprev (Nat.succ_pos i')
                    have hy_eq : y₀ = y := Sum.inr.inj (hpy₀.symm.trans hpy)
                    subst y₀
                    have hx_eq : x = x₀ := hcfn_R x x₀ y γ₂ h2 hcol_in
                    have hpim' : p i' = Sum.inl x₀ := by simpa using hpim
                    have hback : p (i' + 2) = p i' := by
                      have : i' + 2 = i' + 1 + 1 := by omega
                      rw [this, hpi1, hpim', hx_eq]
                    exact hnoback i' (by omega) hback
              exact ⟨⟨x, rfl⟩, x, y, by simpa using hpy, rfl, hcol_out⟩
      obtain ⟨heven_k, hodd_k⟩ := hinv k le_rfl
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨⟨y, hpy⟩, _⟩ := heven_k hk0
        have := hpk.symm.trans hpy; cases this
      · obtain ⟨_, x, y, _, hpx, hcol⟩ := hodd_k hk1
        have hxa : x = a := Sum.inl.inj (hpx.symm.trans hpk)
        subst hxa
        exact hγ₁ y hcol
    -- Define the swapped coloring on E' (when γ₁ = γ₂, swap is identity!)
    let swapCol : Fin D → Fin D := fun γ => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ
    have hswap_inj : Function.Injective swapCol := swapCol_inj γ₁ γ₂
    let c'' : E' → Fin D := fun e =>
      if Reach (Sum.inl e.1.1) ∧ (c' e = γ₁ ∨ c' e = γ₂) then swapCol (c' e) else c' e
    have hreach_edge : ∀ e : E', (c' e = γ₁ ∨ c' e = γ₂) →
        (Reach (Sum.inl e.1.1) ↔ Reach (Sum.inr e.1.2)) := by
      intro e hcol
      have hcfn_e : cfn e.1 = some γ₁ ∨ cfn e.1 = some γ₂ := by
        dsimp only [cfn]; rw [dif_pos e.2]; rcases hcol with h | h <;> simp [h]
      have hst : Hstep (Sum.inl e.1.1) (Sum.inr e.1.2) := hcfn_e
      exact ⟨fun h => h.tail hst, fun h => h.tail (hHsymm (Sum.inl e.1.1) (Sum.inr e.1.2) hst)⟩
    have hc''_L : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcL' e₁ e₂ hne heq
      dsimp only [c''] at hcol
      rw [← heq] at hcol
      by_cases hr : Reach (Sum.inl e₁.1.1)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hc''_R : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcR' e₁ e₂ hne heq
      have hr1 : c'' e₁ = if Reach (Sum.inr e₁.1.2) ∧ (c' e₁ = γ₁ ∨ c' e₁ = γ₂) then swapCol (c' e₁) else c' e₁ := by
        dsimp only [c'']
        by_cases h1 : c' e₁ = γ₁ ∨ c' e₁ = γ₂
        · simp [h1, hreach_edge e₁ h1]
        · simp [h1]
      have hr2 : c'' e₂ = if Reach (Sum.inr e₂.1.2) ∧ (c' e₂ = γ₁ ∨ c' e₂ = γ₂) then swapCol (c' e₂) else c' e₂ := by
        dsimp only [c'']
        by_cases h2 : c' e₂ = γ₁ ∨ c' e₂ = γ₂
        · simp [h2, hreach_edge e₂ h2]
        · simp [h2]
      rw [hr1, hr2, ← heq] at hcol
      by_cases hr : Reach (Sum.inr e₁.1.2)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hfree_a : ∀ e : E', e.1.1 = a → c'' e ≠ γ₁ := by
      intro e hea hcol
      dsimp only [c''] at hcol
      by_cases hne : γ₁ = γ₂
      · subst hne
        have hce : c' e = γ₁ := by
          split_ifs at hcol with h
          · exact h.2.elim id id
          · exact hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hce]
        exact hγ₁ e.1.2 this
      · have hnr : ¬ Reach (Sum.inl e.1.1) := by rw [hea]; exact hnot_reach_a hne
        simp only [hnr, false_and, ↓reduceIte] at hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hcol]
        exact hγ₁ e.1.2 this
    have hfree_b : ∀ e : E', e.1.2 = b → c'' e ≠ γ₁ := by
      intro e heb hcol
      have hrb : Reach (Sum.inr e.1.2) := by rw [heb]
      have hne2 : c' e ≠ γ₂ := by
        intro h2
        have : cfn (e.1.1, b) = some γ₂ := by
          dsimp only [cfn]; rw [← heb, dif_pos e.2, h2]
        exact hγ₂ e.1.1 this
      dsimp only [c''] at hcol
      by_cases h1 : c' e = γ₁
      · have hra : Reach (Sum.inl e.1.1) := (hreach_edge e (Or.inl h1)).mpr hrb
        simp only [hra, h1, true_or, and_self, ↓reduceIte, swapCol] at hcol
        exact hne2 (h1.trans hcol.symm)
      · have hnot : ¬ (c' e = γ₁ ∨ c' e = γ₂) := by tauto
        simp only [hnot, and_false, ↓reduceIte] at hcol
        exact h1 hcol
    -- Extend c'' to insert (a, b) E' by assigning γ₁ to (a, b)
    let c : ↑(insert (a, b) E') → Fin D := fun e =>
      if h : e.1 ∈ E' then c'' ⟨e.1, h⟩ else γ₁
    refine ⟨c, ?_, ?_⟩
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_L ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_a ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_a ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_R ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_b ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_b ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))

end DenseCutColor



-- From `reductions/arxiv-1810.06660.R2.lean:32`.
private theorem densePrism_lineGraph_colorable_of_symm_fn {V : Type*}
    (G : SimpleGraph V) (k : ℕ) (c : V → V → Fin k)
    (hsym : ∀ u v, c u v = c v u)
    (hinj : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c u v ≠ c u w) :
    G.lineGraph.Colorable k := by
  let f : Sym2 V → Fin k := Sym2.lift ⟨c, hsym⟩
  refine ⟨SimpleGraph.Coloring.mk (fun e => f e.1) ?_⟩
  intro e₁ e₂ hadj
  obtain ⟨hne, u, hu₁, hu₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hadj₁ : G.Adj a₁ b₁ := G.mem_edgeSet.mp he₁
      have hadj₂ : G.Adj a₂ b₂ := G.mem_edgeSet.mp he₂
      have hne_sym : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
      change c a₁ b₁ ≠ c a₂ b₂
      rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
      · exact hinj u b₁ b₂ hadj₁ hadj₂ (fun h => hne_sym (h ▸ rfl))
      · rw [hsym a₂ u]
        exact hinj u b₁ a₂ hadj₁ hadj₂.symm (fun h => hne_sym (h ▸ Sym2.eq_swap))
      · rw [hsym a₁ u]
        exact hinj u a₁ b₂ hadj₁.symm hadj₂ (fun h => hne_sym (h ▸ Sym2.eq_swap))
      · rw [hsym a₁ u, hsym a₂ u]
        exact hinj u a₁ a₂ hadj₁.symm hadj₂.symm (fun h => hne_sym (h ▸ rfl))

/-- Color both copies of `F` using `c`, their matching using the missing colors, and
all remaining crossing edges using the disjoint palette of `r`. -/
theorem densePrism_colorable {α : Type*} [DecidableEq α]
    (F : SimpleGraph α) (G : SimpleGraph (α ⊕ α)) {d t : ℕ}
    (c : α → α → Fin (d + 1)) (miss : α → Fin (d + 1))
    (E : Finset (α × α)) (r : ↥E → Fin t)
    (hc_symm : ∀ a b, c a b = c b a)
    (hc_proper : ∀ a b b', F.Adj a b → F.Adj a b' → b ≠ b' → c a b ≠ c a b')
    (hmiss : ∀ a b, F.Adj a b → c a b ≠ miss a)
    (hdiag : ∀ a, (a, a) ∉ E)
    (hr_left : ∀ e e', e.val.1 = e'.val.1 → r e = r e' → e = e')
    (hr_right : ∀ e e', e.val.2 = e'.val.2 → r e = r e' → e = e')
    (hinl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ F.Adj a b)
    (hinr : ∀ a b, G.Adj (.inr a) (.inr b) ↔ F.Adj a b)
    (hcross : ∀ a b, G.Adj (.inl a) (.inr b) ↔ a = b ∨ (a, b) ∈ E) :
    G.lineGraph.Colorable (d + 1 + t) := by
  let crossColor (a b : α) : Fin (d + 1) ⊕ Fin t :=
    if h : (a, b) ∈ E then .inr (r ⟨(a, b), h⟩) else .inl (miss a)
  have cross_diag (a : α) : crossColor a a = .inl (miss a) := by
    simp [crossColor, hdiag a]
  have cross_edge {a b : α} (h : (a, b) ∈ E) :
      crossColor a b = .inr (r ⟨(a, b), h⟩) := by
    simp [crossColor, h]
  have mixed_left {a b x : α} (hf : F.Adj a x) (hg : G.Adj (.inl a) (.inr b)) :
      Sum.inl (c a x) ≠ crossColor a b := by
    rcases (hcross a b).mp hg with rfl | he
    · rw [cross_diag]
      exact fun h => hmiss a x hf (Sum.inl.inj h)
    · rw [cross_edge he]
      exact Sum.inl_ne_inr
  have mixed_right {a b x : α} (hf : F.Adj b x) (hg : G.Adj (.inl a) (.inr b)) :
      Sum.inl (c b x) ≠ crossColor a b := by
    rcases (hcross a b).mp hg with rfl | he
    · rw [cross_diag]
      exact fun h => hmiss a x hf (Sum.inl.inj h)
    · rw [cross_edge he]
      exact Sum.inl_ne_inr
  have cross_left {a b b' : α} (hb : G.Adj (.inl a) (.inr b))
      (hb' : G.Adj (.inl a) (.inr b')) (hne : b ≠ b') : crossColor a b ≠ crossColor a b' := by
    rcases (hcross a b).mp hb with rfl | he <;> rcases (hcross a b').mp hb' with rfl | he'
    · exact (hne rfl).elim
    · rw [cross_diag, cross_edge he']
      exact Sum.inl_ne_inr
    · rw [cross_edge he, cross_diag]
      exact Sum.inr_ne_inl
    · rw [cross_edge he, cross_edge he']
      intro h
      have heq := hr_left ⟨(a, b), he⟩ ⟨(a, b'), he'⟩ rfl (Sum.inr.inj h)
      exact hne (congrArg (fun e : ↥E => e.val.2) heq)
  have cross_right {a a' b : α} (ha : G.Adj (.inl a) (.inr b))
      (ha' : G.Adj (.inl a') (.inr b)) (hne : a ≠ a') : crossColor a b ≠ crossColor a' b := by
    rcases (hcross a b).mp ha with h | he <;> rcases (hcross a' b).mp ha' with h' | he'
    · exact (hne (h.trans h'.symm)).elim
    · subst a
      rw [cross_diag, cross_edge he']
      exact Sum.inl_ne_inr
    · subst a'
      rw [cross_edge he, cross_diag]
      exact Sum.inr_ne_inl
    · rw [cross_edge he, cross_edge he']
      intro h
      have heq := hr_right ⟨(a, b), he⟩ ⟨(a', b), he'⟩ rfl (Sum.inr.inj h)
      exact hne (congrArg (fun e : ↥E => e.val.1) heq)
  let col : (α ⊕ α) → (α ⊕ α) → Fin (d + 1) ⊕ Fin t
    | .inl a, .inl b => .inl (c a b)
    | .inr a, .inr b => .inl (c a b)
    | .inl a, .inr b => crossColor a b
    | .inr b, .inl a => crossColor a b
  apply densePrism_lineGraph_colorable_of_symm_fn G _ (fun u v => finSumFinEquiv (col u v))
  · rintro (a | a) (b | b) <;> simp [col, hc_symm]
  · rintro (a | a) (b | b) (b' | b') hab hab' hne h
    all_goals have heq := finSumFinEquiv.injective h
    · exact hc_proper a b b' ((hinl _ _).mp hab) ((hinl _ _).mp hab')
        (fun h => hne (congrArg Sum.inl h)) (Sum.inl.inj heq)
    · exact mixed_left ((hinl _ _).mp hab) hab' heq
    · exact mixed_left ((hinl _ _).mp hab') hab heq.symm
    · exact cross_left hab hab' (fun h => hne (congrArg Sum.inr h)) heq
    · exact cross_right hab.symm hab'.symm (fun h => hne (congrArg Sum.inl h)) heq
    · exact mixed_right ((hinr _ _).mp hab') hab.symm heq.symm
    · exact mixed_right ((hinr _ _).mp hab) hab'.symm heq
    · exact hc_proper a b b' ((hinr _ _).mp hab) ((hinr _ _).mp hab')
        (fun h => hne (congrArg Sum.inr h)) (Sum.inl.inj heq)



namespace DenseCutColor

variable {α : Type*} [DecidableEq α]

private def pullColumns (E : Finset (α × α)) (σ : Equiv.Perm α) : Finset (α × α) :=
  E.map (Equiv.prodCongr (Equiv.refl α) σ.symm).toEmbedding

/-- Pull back the columns along `σ` and remove the diagonal. -/
def offDiag (E : Finset (α × α)) (σ : Equiv.Perm α) : Finset (α × α) :=
  (pullColumns E σ).filter (fun e => e.1 ≠ e.2)

@[simp] theorem mem_offDiag {E : Finset (α × α)} {σ : Equiv.Perm α} {a b : α} :
    (a, b) ∈ offDiag E σ ↔ (a, σ b) ∈ E ∧ a ≠ b := by
  rw [offDiag, Finset.mem_filter, pullColumns, Finset.mem_map_equiv]
  rfl

/-- Distinct edges in the same row or in the same column receive different colors. -/
def Proper (E : Finset (α × α)) {t : ℕ} (c : E → Fin t) : Prop :=
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂)

private theorem card_filter_offDiag (P : Finset (α × α)) (f : α × α → α)
    (hf : ∀ a, f (a, a) = a) (a : α) (ha : (a, a) ∈ P) :
    ((P.filter fun e => e.1 ≠ e.2).filter fun e => f e = a).card =
      (P.filter fun e => f e = a).card - 1 := by
  have hErase : (P.filter fun e => e.1 ≠ e.2).filter (fun e => f e = a) =
      (P.filter fun e => f e = a).erase (a, a) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hm, hxy⟩, hfa⟩
      exact ⟨fun h => hxy ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm), hm, hfa⟩
    · rintro ⟨hne, hm, hfa⟩
      refine ⟨⟨hm, ?_⟩, hfa⟩
      rintro rfl
      rw [hf] at hfa
      exact hne (Prod.ext hfa hfa)
  rw [hErase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hf a⟩)]

variable [Fintype α]

/-- A fixed color in a proper coloring with `t + 1` colors gives a perfect matching. -/
theorem exists_perm_mem (E : Finset (α × α)) (t : ℕ)
    (hL : ∀ a : α, (E.filter fun e => e.1 = a).card = t + 1)
    (hR : ∀ b : α, (E.filter fun e => e.2 = b).card ≤ t + 1) :
    ∃ σ : Equiv.Perm α, ∀ a, (a, σ a) ∈ E := by
  classical
  obtain ⟨c, hcL, hcR⟩ := bipartite_edge_coloring E (t + 1) (fun a => (hL a).le) hR
  have hEveryRow : ∀ a : α, ∃ e : E, e.1.1 = a ∧ c e = 0 := by
    intro a
    let row := E.filter (fun e => e.1 = a)
    let rowEdge : row → E := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    have hPaint : Function.Injective (c ∘ rowEdge) := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      exact hcL (rowEdge x) (rowEdge y) (fun h => hne (congrArg (fun e : E => e.1) h))
        ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm) hxy
    have hColors : row.attach.image (c ∘ rowEdge) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hPaint, Finset.card_attach, Finset.card_univ,
        Fintype.card_fin, show row.card = t + 1 from hL a]
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp
      (hColors.symm ▸ Finset.mem_univ (0 : Fin (t + 1)))
    exact ⟨rowEdge e, (Finset.mem_filter.mp e.2).2, he⟩
  choose pick hLeft hColor using hEveryRow
  let f : α → α := fun a => (pick a).1.2
  have hInj : Function.Injective f := by
    intro a b hab
    have hPick : pick a = pick b := by
      by_contra hne
      exact hcR (pick a) (pick b) hne hab ((hColor a).trans (hColor b).symm)
    exact (hLeft a).symm.trans ((congrArg (fun e : E => e.1.1) hPick).trans (hLeft b))
  refine ⟨Equiv.ofBijective f ⟨hInj, Finite.surjective_of_injective hInj⟩, fun a => ?_⟩
  change (a, f a) ∈ E
  rw [show (a, f a) = (pick a).1 from Prod.ext (hLeft a).symm rfl]
  exact (pick a).2

/-- Removing a specified perfect matching leaves a `t`-regular, properly `t`-colored cut. -/
theorem offDiag_regular_coloring (E : Finset (α × α)) (t : ℕ)
    (hL : ∀ a : α, (E.filter fun e => e.1 = a).card = t + 1)
    (hR : ∀ b : α, (E.filter fun e => e.2 = b).card = t + 1)
    (σ : Equiv.Perm α) (hσ : ∀ a, (a, σ a) ∈ E) :
    (∀ a : α, ((offDiag E σ).filter fun e => e.1 = a).card = t) ∧
    (∀ b : α, ((offDiag E σ).filter fun e => e.2 = b).card = t) ∧
    ∃ c : offDiag E σ → Fin t, Proper (offDiag E σ) c := by
  have hDiag (a : α) : (a, a) ∈ pullColumns E σ := by
    rw [pullColumns, Finset.mem_map_equiv]
    exact hσ a
  have hRow (a : α) : ((offDiag E σ).filter fun e => e.1 = a).card = t := by
    rw [offDiag, card_filter_offDiag _ Prod.fst (fun _ => rfl) a (hDiag a),
      pullColumns, Finset.filter_map, Finset.card_map]
    exact congrArg (fun d : ℕ => d - 1) (hL a)
  have hCol (b : α) : ((offDiag E σ).filter fun e => e.2 = b).card = t := by
    rw [offDiag, card_filter_offDiag _ Prod.snd (fun _ => rfl) b (hDiag b),
      pullColumns, Finset.filter_map, Finset.card_map]
    have hFilter : (E.filter ((fun e : α × α => e.2 = b) ∘
        (Equiv.prodCongr (Equiv.refl α) σ.symm).toEmbedding)) =
        E.filter (fun e => e.2 = σ b) := by
      ext e
      simp only [Finset.mem_filter, Function.comp_apply]
      exact and_congr_right fun _ => σ.symm_apply_eq
    rw [hFilter, hR, Nat.add_sub_cancel_right]
  exact ⟨hRow, hCol, bipartite_edge_coloring (offDiag E σ) t
    (fun a => (hRow a).le) (fun b => (hCol b).le)⟩

/-- A positive regular cut admits a perfect matching whose removal leaves a regular colored cut. -/
theorem exists_perm_offDiag_regular_coloring (E : Finset (α × α)) (t : ℕ)
    (hL : ∀ a : α, (E.filter fun e => e.1 = a).card = t + 1)
    (hR : ∀ b : α, (E.filter fun e => e.2 = b).card = t + 1) :
    ∃ σ : Equiv.Perm α, (∀ a, (a, σ a) ∈ E) ∧
      (∀ a : α, ((offDiag E σ).filter fun e => e.1 = a).card = t) ∧
      (∀ b : α, ((offDiag E σ).filter fun e => e.2 = b).card = t) ∧
      ∃ c : offDiag E σ → Fin t, Proper (offDiag E σ) c := by
  obtain ⟨σ, hσ⟩ := exists_perm_mem E t hL (fun b => (hR b).le)
  exact ⟨σ, hσ, offDiag_regular_coloring E t hL hR σ hσ⟩

end DenseCutColor



/-! Equal halves identified along a cross matching admit a shared edge coloring. -/
namespace DenseMatched
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem matched_halves (G : SimpleGraph (α ⊕ α)) (F : SimpleGraph α) [DecidableRel F.Adj]
    (E : Finset (α × α)) (d t : ℕ) (σ : Equiv.Perm α) (hσ : ∀ a, (a, σ a) ∈ E)
    (hD : ∀ a, F.degree a ≤ d)
    (hL : ∀ a, (E.filter (fun e => e.1 = a)).card = t+1)
    (hR : ∀ a, (E.filter (fun e => e.2 = a)).card = t+1)
    (hl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ F.Adj a b)
    (hr : ∀ a b, G.Adj (.inr (σ a)) (.inr (σ b)) ↔ F.Adj a b)
    (hc : ∀ a b, G.Adj (.inl a) (.inr b) ↔ (a,b) ∈ E) :
    G.lineGraph.Colorable (d+1+t) := by
  obtain ⟨c, hsym, hproper⟩ := OMA.H1.vizing d _ F rfl hD
  choose miss hmiss using fun a => OMA.H1.exists_miss_of_degree_lt F c a (Nat.lt_succ_of_le (hD a))
  obtain ⟨_, _, r, hrow, hcol⟩ := DenseCutColor.offDiag_regular_coloring E t hL hR σ hσ
  let e := Equiv.sumCongr (Equiv.refl α) σ
  apply (SimpleGraph.colorable_congr (SimpleGraph.Iso.comap e G).lineGraph).mp
  apply densePrism_colorable F (G.comap e) c miss (DenseCutColor.offDiag E σ) r hsym
    (fun a b b' hb hb' hne he => hne (hproper a b b' hb hb' he)) hmiss
    (fun a => by simp) (fun a b he hv => by_contra fun hn => hrow a b hn he hv)
    (fun a b he hv => by_contra fun hn => hcol a b hn he hv) hl hr
  intro a b
  change G.Adj (.inl a) (.inr (σ b)) ↔ _
  rw [hc, DenseCutColor.mem_offDiag]
  by_cases he : a = b
  · subst b; simp [hσ]
  · simp [he]

theorem cliques_of_regular_cut (G : SimpleGraph (α ⊕ α)) (E : Finset (α × α)) (t : ℕ)
    (hL : ∀ a, (E.filter (fun e => e.1 = a)).card = t+1)
    (hR : ∀ a, (E.filter (fun e => e.2 = a)).card = t+1)
    (hl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ a ≠ b)
    (hr : ∀ a b, G.Adj (.inr a) (.inr b) ↔ a ≠ b)
    (hc : ∀ a b, G.Adj (.inl a) (.inr b) ↔ (a,b) ∈ E) :
    G.lineGraph.Colorable (Fintype.card α - 1 + 1 + t) := by
  obtain ⟨σ, hσ, _⟩ := DenseCutColor.exists_perm_offDiag_regular_coloring E t hL hR
  apply matched_halves G ⊤ E _ t σ hσ _ hL hR hl _ hc
  · intro a; simp [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl]
  · intro a b; simpa using hr (σ a) (σ b)
end DenseMatched


namespace DenseCliques

private theorem degree_inl {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph (α ⊕ α)) [DecidableRel G.Adj] (E : Finset (α × α))
    (hl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ a ≠ b)
    (hc : ∀ a b, G.Adj (.inl a) (.inr b) ↔ (a, b) ∈ E) (a : α) :
    G.degree (.inl a) = Fintype.card α - 1 + (E.filter fun p => p.1 = a).card := by
  let row := E.filter (fun p => p.1 = a)
  have hinj : Set.InjOn Prod.snd (row : Set (α × α)) := by
    intro p hp q hq h
    have hp₁ := (Finset.mem_filter.mp (show p ∈ row from hp)).2
    have hq₁ := (Finset.mem_filter.mp (show q ∈ row from hq)).2
    exact Prod.ext (hp₁.trans hq₁.symm) h
  have hneighbors : G.neighborFinset (.inl a) =
      (Finset.univ.erase a).disjSum (row.image Prod.snd) := by
    ext v
    cases v with
    | inl b => simp [SimpleGraph.mem_neighborFinset, hl, ne_comm]
    | inr b =>
      rw [SimpleGraph.mem_neighborFinset, hc, Finset.inr_mem_disjSum, Finset.mem_image]
      constructor
      · intro h
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, hp, rfl⟩
        obtain ⟨hE, heq⟩ := Finset.mem_filter.mp (show (x, y) ∈ row from hp)
        change x = a at heq
        subst a
        exact hE
  rw [← G.card_neighborFinset_eq_degree, hneighbors, Finset.card_disjSum,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Finset.card_image_of_injOn hinj]

private theorem degree_inr {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph (α ⊕ α)) [DecidableRel G.Adj] (E : Finset (α × α))
    (hr : ∀ a b, G.Adj (.inr a) (.inr b) ↔ a ≠ b)
    (hc : ∀ a b, G.Adj (.inl a) (.inr b) ↔ (a, b) ∈ E) (b : α) :
    G.degree (.inr b) = Fintype.card α - 1 + (E.filter fun p => p.2 = b).card := by
  let col := E.filter (fun p => p.2 = b)
  have hinj : Set.InjOn Prod.fst (col : Set (α × α)) := by
    intro p hp q hq h
    have hp₂ := (Finset.mem_filter.mp (show p ∈ col from hp)).2
    have hq₂ := (Finset.mem_filter.mp (show q ∈ col from hq)).2
    exact Prod.ext h (hp₂.trans hq₂.symm)
  have hneighbors : G.neighborFinset (.inr b) =
      (col.image Prod.fst).disjSum (Finset.univ.erase b) := by
    ext v
    cases v with
    | inl a =>
      rw [SimpleGraph.mem_neighborFinset, G.adj_comm, hc, Finset.inl_mem_disjSum,
        Finset.mem_image]
      constructor
      · intro h
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, hp, rfl⟩
        obtain ⟨hE, heq⟩ := Finset.mem_filter.mp (show (x, y) ∈ col from hp)
        change y = b at heq
        subst b
        exact hE
    | inr a => simp [SimpleGraph.mem_neighborFinset, hr, ne_comm]
  rw [← G.card_neighborFinset_eq_degree, hneighbors, Finset.card_disjSum,
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
    Finset.card_image_of_injOn hinj, Nat.add_comm]

/-- A `k`-regular graph partitioned into two cliques of the same nonzero size has a
`k`-edge-coloring when `k` is at least the size of either clique. -/
theorem colorable_of_regular {V α : Type*} [Fintype V] [Fintype α] [Nonempty α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ α ⊕ α) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : Fintype.card α ≤ k)
    (hl : ∀ a b : α, a ≠ b → G.Adj (e.symm (.inl a)) (e.symm (.inl b)))
    (hr : ∀ a b : α, a ≠ b → G.Adj (e.symm (.inr a)) (e.symm (.inr b))) :
    G.lineGraph.Colorable k := by
  classical
  let H := G.comap e.symm
  let f : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have hregH (x : α ⊕ α) : H.degree x = k :=
    (f.degree_eq x).symm.trans (hreg.degree_eq (f x))
  let E : Finset (α × α) := Finset.univ.filter (fun p => H.Adj (.inl p.1) (.inr p.2))
  let t := k - Fintype.card α
  have hlH (a b : α) : H.Adj (.inl a) (.inl b) ↔ a ≠ b :=
    ⟨fun h heq => h.ne (congrArg Sum.inl heq), hl a b⟩
  have hrH (a b : α) : H.Adj (.inr a) (.inr b) ↔ a ≠ b :=
    ⟨fun h heq => h.ne (congrArg Sum.inr heq), hr a b⟩
  have hcH (a b : α) : H.Adj (.inl a) (.inr b) ↔ (a, b) ∈ E := by
    simp [E]
  have htotal : Fintype.card α - 1 + 1 + t = k := by
    have hpos := Fintype.card_pos (α := α)
    dsimp [t]
    omega
  have hL (a : α) : (E.filter (fun p => p.1 = a)).card = t + 1 := by
    have h := (degree_inl H E hlH hcH a).symm.trans (hregH (.inl a))
    omega
  have hR (b : α) : (E.filter (fun p => p.2 = b)).card = t + 1 := by
    have h := (degree_inr H E hrH hcH b).symm.trans (hregH (.inr b))
    omega
  have hcol := DenseMatched.cliques_of_regular_cut H E t hL hR hlH hrH hcH
  rw [htotal] at hcol
  exact SimpleGraph.Colorable.of_hom f.symm.lineGraph.toHom hcol

end DenseCliques


theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k m G _ hreg hm hk e hl hr
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact DenseCliques.colorable_of_regular G e hreg (by simpa using hk) hl hr
