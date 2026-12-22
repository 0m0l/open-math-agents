import OMAReductions.R_arxiv_2302_11668_R1_H1_R1_H1_R1

-- ===== Layer0.lean =====
/-!
Project FDN, H1, package G1-A, Layer 0 (interface v1): f-dominating r-colourings as finite
weighted families of vertex sets.

Conventions.
* Everything lives in one ambient vertex type `V` with a fixed graph `G`; a colouring lives on a
  vertex set `C : Finset V` (think: the induced subgraph `G[C]`). Its weight `w : Finset V → ℝ`
  is supported on subsets of `C`. A vertex `v ∈ C` is dominated by `S ⊆ C` iff `v ∈ S` or some
  `u ∈ S` is adjacent to `v`; since `S ⊆ C` only neighbours inside `C` count, exactly as in `G[C]`.
* `IsFDomColOn G C f r w`: `w ≥ 0`, supported on subsets of `C`, total weight `1`, every `v ∈ C`
  has load (probability of `v ∈ D`) exactly `r`, and is dominated with probability `≥ f v`.
  The paper's f-dominating r-colouring of G[C].
* Weights are real; computed certificates enter through a rational checker (layer 1, later).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pushforward of weights along a map of vertex sets. -/
noncomputable def push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) : ℝ :=
  ∑ S : Finset α, if φ S = T then w S else 0

lemma sum_push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (P : Finset β → Prop) [DecidablePred P] :
    ∑ T : Finset β, (if P T then push φ w T else 0) = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
  unfold push
  calc ∑ T : Finset β, (if P T then ∑ S : Finset α, (if φ S = T then w S else 0) else 0)
      = ∑ T : Finset β, ∑ S : Finset α, (if φ S = T then (if P T then w S else 0) else 0) := by
        apply Finset.sum_congr rfl; intro T _
        by_cases hP : P T
        · simp only [hP, if_true]
        · simp only [hP, if_false]; symm; apply Finset.sum_eq_zero; intro S _; split_ifs <;> rfl
    _ = ∑ S : Finset α, ∑ T : Finset β, (if φ S = T then (if P T then w S else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_ite_eq]; simp

lemma push_nonneg {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (hw : ∀ S, 0 ≤ w S) (T : Finset β) :
    0 ≤ push φ w T :=
  Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw S]

lemma push_ne_zero {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) (h : push φ w T ≠ 0) :
    ∃ S, φ S = T ∧ w S ≠ 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : φ S = T
  · rw [if_pos e] at hS; exact ⟨S, e, hS⟩
  · rw [if_neg e] at hS; exact absurd rfl hS

lemma sum_ite_mono {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ S, 0 ≤ w S) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ S, w S ≠ 0 → P S → Q S) :
    ∑ S, (if P S then w S else 0) ≤ ∑ S, (if Q S then w S else 0) := by
  apply Finset.sum_le_sum; intro S _
  by_cases h0 : w S = 0
  · simp [h0]
  by_cases hp : P S
  · simp [hp, hPQ S h0 hp]
  · rw [if_neg hp]; split_ifs <;> simp [hw S]

/-- `S` dominates `v`: `v ∈ S` or a neighbour of `v` is in `S`. -/
def Dominates (G : SimpleGraph V) (S : Finset V) (v : V) : Prop := v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- Load of `v`: total weight of the sets containing `v`. -/
noncomputable def load (w : Finset V → ℝ) (v : V) : ℝ := ∑ S : Finset V, if v ∈ S then w S else 0

/-- Domination probability of `v`. -/
noncomputable def domProb (G : SimpleGraph V) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S : Finset V, if Dominates G S v then w S else 0

/-- An f-dominating r-colouring of `G[C]`, as a weighted family. -/
def IsFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) (w : Finset V → ℝ) :
    Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → S ⊆ C) ∧ ∑ S : Finset V, w S = 1 ∧
    (∀ v ∈ C, load w v = r) ∧ (∀ v ∈ C, f v ≤ domProb G w v)

/-- Existence form. -/
def HasFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) : Prop :=
  ∃ w, IsFDomColOn G C f r w

/-- **Bridge.** A dominating r-colouring of the whole graph (demand 1 everywhere) gives
`1 / r ≤ fdn G`. With `r = 2/5` this is `5/2 ≤ fdn G`. -/
theorem le_fdn_of_col [Nonempty V] (G : SimpleGraph V) (r : ℝ) (hr : 0 < r)
    (h : HasFDomColOn G Finset.univ (fun _ => 1) r) : 1 / r ≤ fdn G := by
  obtain ⟨w, hw0, -, htot, hload, hdom⟩ := h
  -- all weight sits on dominating sets
  have hzero : ∀ S, ¬ IsDominating G S → w S = 0 := by
    intro S hS
    simp only [IsDominating, not_forall] at hS
    obtain ⟨v, hv⟩ := hS
    have h1 := hdom v (Finset.mem_univ v)
    have hsplit : ∑ S : Finset V, w S = domProb G w v +
        ∑ S : Finset V, (if Dominates G S v then 0 else w S) := by
      unfold domProb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
    have hrest : ∑ S : Finset V, (if Dominates G S v then 0 else w S) = 0 := by
      have hnn : 0 ≤ ∑ S : Finset V, (if Dominates G S v then 0 else w S) :=
        Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw0 S]
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => by
      split_ifs <;> simp [hw0 S])).1 hrest S (Finset.mem_univ S)
    rwa [if_neg (show ¬ Dominates G S v from hv)] at this
  have hbdd : BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro t ⟨p, hp0, hpd, hpc, rfl⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have key : ∀ S : Finset V, p S ≤ ∑ x : V, (if x ∈ S then p S else 0) := by
      intro S
      by_cases hS : IsDominating G S
      · obtain ⟨x, hx⟩ : S.Nonempty := by
          rcases hS v₀ with h | ⟨u, hu, -⟩
          · exact ⟨v₀, h⟩
          · exact ⟨u, hu⟩
        calc p S = (if x ∈ S then p S else 0) := by simp [hx]
          _ ≤ ∑ y : V, (if y ∈ S then p S else 0) :=
            Finset.single_le_sum (f := fun y => if y ∈ S then p S else 0)
              (fun y _ => by split_ifs <;> simp [hp0 S]) (Finset.mem_univ x)
      · rw [hpd S hS]; exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp
    calc ∑ S, p S ≤ ∑ S : Finset V, ∑ x : V, (if x ∈ S then p S else 0) :=
          Finset.sum_le_sum fun S _ => key S
      _ = ∑ x : V, ∑ S : Finset V, (if x ∈ S then p S else 0) := Finset.sum_comm
      _ ≤ ∑ x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ => hpc x
      _ = Fintype.card V := by simp
  apply le_csSup hbdd
  refine ⟨fun S => w S / r, fun S => div_nonneg (hw0 S) hr.le,
    fun S hS => by show w S / r = 0; rw [hzero S hS, zero_div], fun v => ?_, ?_⟩
  · have := hload v (Finset.mem_univ v)
    unfold load at this
    have e : ∑ S : Finset V, (if v ∈ S then w S / r else 0) =
        (∑ S : Finset V, if v ∈ S then w S else 0) / r := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
    rw [e, this, div_self hr.ne']
  · rw [← Finset.sum_div, htot]

/-- **Mixture** of two colourings of the same `G[C]`. -/
theorem IsFDomColOn.mix {G : SimpleGraph V} {C : Finset V} {f g : V → ℝ} {r s : ℝ}
    {w₁ w₂ : Finset V → ℝ} (h₁ : IsFDomColOn G C f r w₁) (h₂ : IsFDomColOn G C g s w₂)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsFDomColOn G C (fun v => α * f v + (1 - α) * g v) (α * r + (1 - α) * s)
      (fun S => α * w₁ S + (1 - α) * w₂ S) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h₁
  obtain ⟨b0, b1, b2, b3, b4⟩ := h₂
  have lin : ∀ (P : Finset V → Prop) [DecidablePred P], ∑ S : Finset V,
      (if P S then α * w₁ S + (1 - α) * w₂ S else 0) =
      α * (∑ S : Finset V, if P S then w₁ S else 0) +
        (1 - α) * (∑ S : Finset V, if P S then w₂ S else 0) := by
    intro P _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
  refine ⟨fun S => add_nonneg (mul_nonneg h0 (a0 S)) (mul_nonneg (by linarith) (b0 S)),
    fun S hS => ?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : w₁ S = 0
    · have : w₂ S ≠ 0 := fun h' => hS (by simp [h, h'])
      exact b1 S this
    · exact a1 S h
  · have := lin (fun _ => True); simp only [if_true] at this
    rw [this, a2, b2]; ring
  · unfold load; rw [lin (fun S => v ∈ S)]
    have e1 := a3 v hv; have e2 := b3 v hv; unfold load at e1 e2; rw [e1, e2]
  · unfold domProb; rw [lin (fun S => Dominates G S v)]
    have e1 := a4 v hv; have e2 := b4 v hv; unfold domProb at e1 e2
    have : 0 ≤ 1 - α := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_left e2 this]

/-- **Weaker demand.** -/
theorem IsFDomColOn.mono_demand {G : SimpleGraph V} {C : Finset V} {f g : V → ℝ} {r : ℝ}
    {w : Finset V → ℝ} (h : IsFDomColOn G C g r w) (hfg : ∀ v ∈ C, f v ≤ g v) :
    IsFDomColOn G C f r w := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  exact ⟨a0, a1, a2, a3, fun v hv => (hfg v hv).trans (a4 v hv)⟩

/-- **More edges.** A colouring of `G[C]` is one of `G'[C]` when `G ≤ G'`. -/
theorem IsFDomColOn.mono_graph {G G' : SimpleGraph V} (hGG : G ≤ G') {C : Finset V}
    {f : V → ℝ} {r : ℝ} {w : Finset V → ℝ} (h : IsFDomColOn G C f r w) :
    IsFDomColOn G' C f r w := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  refine ⟨a0, a1, a2, a3, fun v hv => (a4 v hv).trans ?_⟩
  unfold domProb
  apply sum_ite_mono w a0
  intro S _ h
  rcases h with h | ⟨u, hu, huv⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hu, hGG huv⟩

/-- **Relabelling** along an embedding `e : W ↪ V` that maps edges of `H` to edges of `G`: a
colouring of `H` (on all of `W`) pushes forward to one of `G[e(W)]`, with any demand `f'`
bounded by `f ∘ e` on the image. -/
theorem HasFDomColOn.map {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : W ↪ V) (he : ∀ a b, H.Adj a b → G.Adj (e a) (e b))
    {f : W → ℝ} {r : ℝ} (h : HasFDomColOn H Finset.univ f r)
    (f' : V → ℝ) (hf' : ∀ a, f' (e a) ≤ f a) :
    HasFDomColOn G (Finset.univ.map e) f' r := by
  obtain ⟨w, a0, -, a2, a3, a4⟩ := h
  refine ⟨push (fun S => S.map e) w, push_nonneg _ w a0, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, rfl, -⟩ := push_ne_zero _ w T hT
    exact Finset.map_subset_map.2 (Finset.subset_univ S)
  · have := sum_push (fun S => S.map e) w (fun _ => True)
    simp only [if_true] at this; rw [this, a2]
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    unfold load
    rw [sum_push (fun S => S.map e) w (fun T => e a ∈ T)]
    have := a3 a (Finset.mem_univ a); unfold load at this
    rw [← this]
    apply Finset.sum_congr rfl; intro S _
    simp [Finset.mem_map' e]
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    refine (hf' a).trans ((a4 a (Finset.mem_univ a)).trans ?_)
    unfold domProb
    rw [sum_push (fun S => S.map e) w (fun T => Dominates G T (e a))]
    apply sum_ite_mono w a0
    intro S _ h
    rcases h with h | ⟨u, hu, hua⟩
    · exact Or.inl (Finset.mem_map_of_mem e h)
    · exact Or.inr ⟨e u, Finset.mem_map_of_mem e hu, he u a hua⟩

/-- **Restriction (marginal)** to `U ⊆ C`: `wU T = ∑ {w S | S ∩ U = T}`. Loads on `U` are kept;
the demand is kept at every `v ∈ U` whose neighbours in `C` all lie in `U`, and dropped
(set to `0`) elsewhere. -/
noncomputable def marginal (U : Finset V) (w : Finset V → ℝ) (T : Finset V) : ℝ :=
  ∑ S : Finset V, if S ∩ U = T then w S else 0

theorem IsFDomColOn.restrict {G : SimpleGraph V} {C U : Finset V} (hU : U ⊆ C) {f : V → ℝ}
    {r : ℝ} {w : Finset V → ℝ} (h : IsFDomColOn G C f r w) :
    IsFDomColOn G U (fun v => if ∀ u ∈ C, G.Adj u v → u ∈ U then f v else 0) r
      (marginal U w) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  have hm : marginal U w = push (fun S => S ∩ U) w := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T; rw [hm]; exact push_nonneg _ w a0 T
  · intro T hT; rw [hm] at hT
    obtain ⟨S, rfl, -⟩ := push_ne_zero _ w T hT
    exact Finset.inter_subset_right
  · have := sum_push (fun S => S ∩ U) w (fun _ => True)
    simp only [if_true] at this; rw [hm, this, a2]
  · intro v hv
    unfold load; rw [hm, sum_push (fun S => S ∩ U) w (fun T => v ∈ T)]
    have := a3 v (hU hv); unfold load at this; rw [← this]
    apply Finset.sum_congr rfl; intro S _
    simp [Finset.mem_inter, hv]
  · intro v hv
    show (if ∀ u ∈ C, G.Adj u v → u ∈ U then f v else 0) ≤ domProb G (marginal U w) v
    split_ifs with hN
    · refine (a4 v (hU hv)).trans ?_
      unfold domProb; rw [hm, sum_push (fun S => S ∩ U) w (fun T => Dominates G T v)]
      apply sum_ite_mono w a0
      intro S hS h
      rcases h with h | ⟨u, hu, huv⟩
      · exact Or.inl (Finset.mem_inter.2 ⟨h, hv⟩)
      · exact Or.inr ⟨u, Finset.mem_inter.2 ⟨hu, hN u (a1 S hS hu) huv⟩, huv⟩
    · unfold domProb
      exact Finset.sum_nonneg fun T _ => by
        by_cases h : Dominates G T v
        · rw [if_pos h, hm]; exact push_nonneg _ w a0 T
        · rw [if_neg h]

end OMA.FDN1

-- ===== SmallCore.lean =====
namespace OMA.FDN1.Small
open SimpleGraph

variable {n k : Nat}

/-- Lexicographic slot for an unordered pair of distinct vertices. -/
def slot (n a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  i * (2 * n - i - 1) / 2 + (j - i - 1)

theorem slot_comm (n a b : Nat) : slot n a b = slot n b a := by
  simp [slot, min_comm, max_comm]

def graph (n mask : Nat) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ mask.testBit (slot n a.val b.val) = true
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, by rw [slot_comm n b.val a.val]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n mask : Nat) : DecidableRel (graph n mask).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ mask.testBit (slot n a.val b.val) = true))

def labelled (n : Nat) (G : SimpleGraph (Fin n)) (yes no : Nat) : Prop :=
  ∀ a b : Fin n, a ≠ b →
    (yes.testBit (slot n a.val b.val) = true → G.Adj a b) ∧
    (no.testBit (slot n a.val b.val) = true → ¬ G.Adj a b)

/-- A branch choice is made using the ordered pair supplied by the certificate. -/
theorem labelled_add {n : Nat} {G : SimpleGraph (Fin n)} {yes no : Nat}
    {a b : Fin n}
    (unique : ∀ x y : Fin n, x ≠ y → slot n x.val y.val = slot n a.val b.val →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (h : labelled n G yes no) :
    (G.Adj a b → labelled n G (yes ||| 2 ^ slot n a.val b.val) no) ∧
    (¬ G.Adj a b → labelled n G yes (no ||| 2 ^ slot n a.val b.val)) := by
  have ofslot : ∀ x y : Fin n, x ≠ y → slot n x.val y.val = slot n a.val b.val →
      (G.Adj x y ↔ G.Adj a b) := by
    intro x y hxy he
    rcases unique x y hxy he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact G.adj_comm _ _
  refine ⟨?_, ?_⟩
  · intro hab x y hxy
    refine ⟨?_, (h x y hxy).2⟩
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    rintro (hx | hx)
    · exact (h x y hxy).1 hx
    · exact (ofslot x y hxy hx.symm).2 hab
  · intro hab x y hxy
    refine ⟨(h x y hxy).1, ?_⟩
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    rintro (hx | hx)
    · exact (h x y hxy).2 hx
    · exact fun ha => hab ((ofslot x y hxy hx.symm).1 ha)

def permutation (swaps : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  match swaps with
  | [] => Equiv.refl _
  | (a,b) :: rest => (permutation rest).trans (Equiv.swap a b)

def allV (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

theorem allV_true {n : Nat} {p : Fin n → Bool} (h : allV n p = true) (a : Fin n) :
    p a = true :=
  List.all_eq_true.mp h a (List.mem_finRange a)

def anyV (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).any p

theorem anyV_true {n : Nat} {p : Fin n → Bool} (h : anyV n p = true) :
    ∃ a : Fin n, p a = true := by
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  exact ⟨a, ha⟩

def absent (n no : Nat) (a b : Fin n) : Bool := no.testBit (slot n a.val b.val)

theorem side_of_walk {n : Nat} {G : SimpleGraph (Fin n)} {s : Fin n → Bool}
    (same : ∀ a b, G.Adj a b → s a = s b) {a b : Fin n} (w : G.Walk a b) :
    s a = s b := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (same _ _ h).trans ih

/-- Upper bound graph with every still possible edge. -/
def upperGraph (n no : Nat) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ absent n no a b = false
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa [absent, slot_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n no : Nat) : DecidableRel (upperGraph n no).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ absent n no a b = false))

def degreeB {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) : Nat :=
  ((List.finRange n).filter fun b => decide (G.Adj a b)).length

theorem degreeB_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) :
    degreeB G a = G.degree a := by
  let l := (List.finRange n).filter fun b => decide (G.Adj a b)
  have nd : l.Nodup := (List.nodup_finRange n).filter _
  have h : l.toFinset = G.neighborFinset a := by
    ext b
    simp [l, G.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, ← h, List.toFinset_card_of_nodup nd]
  rfl

theorem lower_le {G : SimpleGraph (Fin n)} {yes no : Nat} (h : labelled n G yes no) :
    graph n yes ≤ G := fun a b e => (h a b e.1).1 e.2

theorem le_upper {G : SimpleGraph (Fin n)} {yes no : Nat} (h : labelled n G yes no) :
    G ≤ upperGraph n no := by
  intro a b e
  refine ⟨e.ne, ?_⟩
  cases hm : absent n no a b
  · rfl
  · exact False.elim ((h a b e.ne).2 hm e)

noncomputable def leafDemand {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) : ℝ :=
  if G.degree a = 1 then 4 / 5 else 1

def Good {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  HasFDomColOn G Finset.univ (leafDemand G) (2 / 5)

def Classified (bad : List Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  Good G ∨ ∃ m ∈ bad, ∃ p : Equiv.Perm (Fin n),
    ∀ a b, (graph n m).Adj a b ↔ G.Adj (p a) (p b)

def InBlock (d : Nat) (a b : Fin n) : Prop :=
  0 < a.val ∧ a.val < b.val ∧ (b.val ≤ d ∨ d < a.val)

instance (d : Nat) (a b : Fin n) : Decidable (InBlock d a b) :=
  inferInstanceAs (Decidable (0 < a.val ∧ a.val < b.val ∧ (b.val ≤ d ∨ d < a.val)))

def Ordered (d : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (∀ v, G.degree v ≤ d) ∧ ∀ a b, InBlock d a b → G.degree b ≤ G.degree a

/-- The permutation is stored as a sequence of swaps, one base-64 digit per pair. -/
def swaps (fuel code : Nat) : List (Fin (k+1) × Fin (k+1)) :=
  match fuel with
  | 0 => []
  | fuel+1 =>
    if code = 0 then [] else
      (Fin.ofNat _ (code % 8), Fin.ofNat _ (code / 8 % 8)) :: swaps fuel (code / 64)

inductive Tree (n : Nat) where
  | take (m code : Nat)
  | exception (m code : Nat)
  | cut (side : Nat)
  | aboveDegree (v : Fin n)
  | outOfOrder (a b : Fin n)
  | split (a b : Fin n) (present absent : Tree n)

def check (good bad : List Nat) (d : Nat) (tree : Tree (k+1)) (yes no : Nat) : Bool :=
  let n := k+1
  match tree with
  | .take m code =>
      let p := permutation (swaps n code)
      good.contains m &&
        allV n (fun a => !decide (degreeB (graph n m) a = 1) ||
          decide (degreeB (upperGraph n no) (p a) ≤ 1)) &&
        allV n (fun a => allV n fun b =>
          !decide ((graph n m).Adj a b) || yes.testBit (slot n (p a).val (p b).val))
  | .exception m code =>
      let p := permutation (swaps n code)
      bad.contains m && allV n (fun a => allV n fun b =>
        if a = b then true else if (graph n m).Adj a b then
          yes.testBit (slot n (p a).val (p b).val)
        else absent n no (p a) (p b))
  | .cut side =>
      anyV n (fun a => side.testBit a.val) &&
      anyV n (fun a => !side.testBit a.val) &&
      allV n (fun a => allV n fun b =>
        !side.testBit a.val || side.testBit b.val || absent n no a b)
  | .aboveDegree v => decide (d < degreeB (graph n yes) v)
  | .outOfOrder a b =>
      decide (InBlock d a b) && decide (degreeB (upperGraph n no) a < degreeB (graph n yes) b)
  | .split a b present missing =>
      let bit := 2 ^ slot n a.val b.val
      decide (a ≠ b) &&
        check good bad d present (yes ||| bit) no && check good bad d missing yes (no ||| bit)

def UniqueSlots (n : Nat) : Prop :=
  ∀ x y a b : Fin n, x ≠ y → a ≠ b →
    slot n x.val y.val = slot n a.val b.val → (x = a ∧ y = b) ∨ (x = b ∧ y = a)

abbrev decidableComap {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : W → V) : DecidableRel (G.comap p).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (p a) (p b)))

theorem good_of_embedding {n : Nat} {H G : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (e : Equiv.Perm (Fin n))
    (he : ∀ a b, H.Adj a b → G.Adj (e a) (e b))
    (hleaf : ∀ v, H.degree v = 1 → G.degree (e v) ≤ 1)
    (h : Good H) : Good G := by
  have hincl : H ≤ G.comap e := he
  let : DecidableRel (G.comap e).Adj := decidableComap G e
  let iso : G.comap e ≃g G := Iso.comap e G
  have hdem : ∀ a, leafDemand G (e a) ≤ leafDemand H a := by
    intro a
    by_cases h1 : H.degree a = 1
    · have hmon : H.degree a ≤ G.degree (e a) := calc
        H.degree a ≤ (G.comap e).degree a := H.degree_le_of_le (v := a) hincl
        _ = G.degree (e a) := (iso.degree_eq a).symm
      have ha := hleaf a h1
      have heq : G.degree (e a) = 1 := by omega
      simp [leafDemand, h1, heq]
    · simp only [leafDemand, if_neg h1]
      split <;> norm_num
  have result := HasFDomColOn.map e.toEmbedding he h (leafDemand G) hdem
  have heq : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext v
    simp
  simpa [heq, Good] using result

theorem check_sound {k d : Nat} (good bad : List Nat) (t : Tree (k+1))
    (unique : UniqueSlots (k+1)) (goodCerts : ∀ r ∈ good, Good (graph (k+1) r))
    (G : SimpleGraph (Fin (k+1))) [DecidableRel G.Adj]
    (connected : G.Connected) (ordered : Ordered d G)
    (yes no : Nat) (fixed : labelled (k+1) G yes no)
    (cert : check good bad d t yes no = true) : Classified bad G := by
  induction t generalizing yes no with
  | take r code =>
    simp only [check, Bool.and_eq_true, List.contains_iff_mem] at cert
    let p : Equiv.Perm (Fin (k+1)) := permutation (swaps (k+1) code)
    apply Or.inl
    refine good_of_embedding p ?_ ?_ (goodCerts r cert.1.1)
    · intro a b hab
      have hab' : p a ≠ p b := fun h => hab.1 (p.injective h)
      have hit := allV_true (allV_true cert.2 a) b
      simp only [decide_eq_true hab, Bool.not_true, Bool.false_or] at hit
      exact (fixed _ _ hab').1 hit
    · intro a ha
      have hit := allV_true cert.1.2 a
      rw [degreeB_eq, decide_eq_true ha, Bool.not_true, Bool.false_or,
          decide_eq_true_eq, degreeB_eq] at hit
      exact (G.degree_le_of_le (v := p a) (le_upper fixed)).trans hit
  | exception r code =>
    simp only [check, Bool.and_eq_true, List.contains_iff_mem] at cert
    let p : Equiv.Perm (Fin (k+1)) := permutation (swaps (k+1) code)
    apply Or.inr
    refine ⟨r, cert.1, p, fun a b => ?_⟩
    by_cases hab : a = b
    · subst b
      simp
    · have hab' : p a ≠ p b := fun h => hab (p.injective h)
      have hit := allV_true (allV_true cert.2 a) b
      simp only [if_neg hab] at hit
      by_cases ha : (graph (k+1) r).Adj a b
      · simp only [if_pos ha] at hit
        exact ⟨fun _ => (fixed _ _ hab').1 hit, fun _ => ha⟩
      · simp only [if_neg ha] at hit
        exact ⟨fun h => (ha h).elim, fun h => ((fixed _ _ hab').2 hit h).elim⟩
  | cut side =>
    exfalso
    simp only [check, Bool.and_eq_true] at cert
    obtain ⟨a, ha⟩ := anyV_true cert.1.1
    obtain ⟨b, hb⟩ := anyV_true cert.1.2
    have forward : ∀ x y, side.testBit (x : Fin (k+1)).val = true →
        side.testBit (y : Fin (k+1)).val = false → ¬ G.Adj x y := by
      intro x y hx hy hxy
      have h := allV_true (allV_true cert.2 x) y
      simp [hx, hy] at h
      exact (fixed _ _ hxy.ne).2 h hxy
    have same : ∀ x y, G.Adj x y → side.testBit x.val = side.testBit y.val := by
      intro x y h
      cases hx : side.testBit x.val <;> cases hy : side.testBit y.val
      · rfl
      · exact False.elim (forward y x hy hx h.symm)
      · exact False.elim (forward x y hx hy h)
      · rfl
    obtain ⟨w⟩ := connected a b
    have equal := side_of_walk same w
    simp [ha] at equal
    simp [equal] at hb
  | aboveDegree v =>
    simp only [check, decide_eq_true_eq, degreeB_eq] at cert
    have lo := (graph (k+1) yes).degree_le_of_le (v := v) (lower_le fixed)
    exact (Nat.not_lt_of_ge (lo.trans (ordered.1 v)) cert).elim
  | outOfOrder a b =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, degreeB_eq] at cert
    have lo := (graph (k+1) yes).degree_le_of_le (v := b) (lower_le fixed)
    have hi := G.degree_le_of_le (v := a) (le_upper fixed)
    exact (Nat.not_lt_of_ge (lo.trans ((ordered.2 a b cert.1).trans hi)) cert.2).elim
  | split a b t u it iu =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at cert
    have h := labelled_add (fun x y hxy => unique x y a b hxy cert.1.1) fixed
    by_cases hab : G.Adj a b
    · exact it _ _ (h.1 hab) cert.1.2
    · exact iu _ _ (h.2 hab) cert.2

end OMA.FDN1.Small

-- ===== SmallNormalize.lean =====
namespace OMA.FDN1.Small

open SimpleGraph

theorem sorted_root {k : Nat} (G : SimpleGraph (Fin (k+1))) [DecidableRel G.Adj] :
    ∃ (p : Equiv.Perm (Fin (k+1))) (d : Nat), d = G.maxDegree ∧ d ≤ k ∧
      (∀ i : Fin k, G.Adj (p 0) (p i.succ) ↔ i.val < d) ∧
      (∀ v, G.degree (p v) ≤ d) ∧
      (∀ a b, InBlock d a b → G.degree (p b) ≤ G.degree (p a)) := by
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  let all := List.finRange (k+1)
  let rest := all.erase r
  let p₀ := fun v => decide (G.Adj r v)
  let left₀ := rest.filter p₀
  let right₀ := rest.filter fun v => !p₀ v
  let le := fun a b => decide (G.degree b ≤ G.degree a)
  let left := left₀.mergeSort le
  let right := right₀.mergeSort le
  let l := r :: (left ++ right)
  have perm : l.Perm all := by
    have h₁ := (List.mergeSort_perm left₀ le).append (List.mergeSort_perm right₀ le)
    have h₂ := List.filter_append_perm p₀ rest
    exact ((h₁.trans h₂).cons r).trans
      (List.perm_cons_erase (l := all) (List.mem_finRange r)).symm
  have llen : l.length = k+1 := by simpa [all] using perm.length_eq
  have nd : l.Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have allmem (v) : v ∈ l := perm.mem_iff.mpr (List.mem_finRange v)
  let p := (finCongr llen.symm).trans (List.Nodup.getEquivOfForallMemList l nd allmem)
  have hget (v : Fin (k+1)) : p v = l[v.val]'(by rw [llen]; exact v.isLt) := rfl
  have root : p 0 = r := by rw [hget]; rfl
  let d := G.degree r
  have leftMem (v) : v ∈ left ↔ G.Adj r v := by
    rw [List.mem_mergeSort]
    simp only [left₀, List.mem_filter, p₀, decide_eq_true_eq]
    refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
    exact (List.mem_erase_of_ne ha.ne.symm).mpr (List.mem_finRange v)
  have rightMem (v) : v ∈ right → ¬ G.Adj r v := by
    rw [List.mem_mergeSort]
    simp only [right₀, List.mem_filter, p₀, Bool.not_eq_true', decide_eq_false_iff_not]
    exact And.right
  have leftLen : left.length = d := by
    have ndl : left.Nodup := (List.nodup_cons.mp nd).2.of_append_left
    have ce : left.toFinset = G.neighborFinset r := by
      ext v
      simp [G.mem_neighborFinset, leftMem]
    rw [← List.toFinset_card_of_nodup ndl, ce, G.card_neighborFinset_eq_degree]
  have dmax : d ≤ k := by
    have h := G.degree_lt_card_verts r
    simp only [Fintype.card_fin] at h
    omega
  have tailGet (v : Fin (k+1)) (vp : 0 < v.val) :
      p v = (left ++ right)[v.val-1]'(by
        have h : (left ++ right).length + 1 = k+1 := llen
        have hv := v.isLt
        omega) := by
    have eq : (⟨v.val, by rw [llen]; exact v.isLt⟩ : Fin l.length) =
        ⟨(v.val-1)+1, by rw [llen]; have h := v.isLt; omega⟩ := Fin.ext (by change v.val = v.val - 1 + 1; omega)
    exact congrArg l.get eq
  have leftGet (v : Fin (k+1)) (vp : 0 < v.val) (hv : v.val ≤ d) :
      p v = left[v.val-1]'(by rw [leftLen]; omega) := by
    rw [tailGet v vp, List.getElem_append_left (by rw [leftLen]; omega)]
  have rightGet (v : Fin (k+1)) (hv : d < v.val) :
      p v = right[v.val-1-d]'(by
        have h : left.length + right.length + 1 = k+1 := by simpa [l, Nat.add_comm, Nat.add_assoc] using llen
        rw [leftLen] at h
        have hvmax := v.isLt
        omega) := by
    rw [tailGet v (by omega), List.getElem_append_right (by rw [leftLen]; omega)]
    exact congrArg right.get (Fin.ext (by simp [leftLen]))
  have orderedL : left.Pairwise fun a b => G.degree b ≤ G.degree a := by
    have h := List.pairwise_mergeSort (le := le)
      (fun _ _ _ hab hbc => by simpa [le] using (of_decide_eq_true hbc : _ ≤ _).trans (of_decide_eq_true hab))
      (fun a b => by simpa [le] using le_total (G.degree b) (G.degree a)) left₀
    simpa [left, le] using h
  have orderedR : right.Pairwise fun a b => G.degree b ≤ G.degree a := by
    have h := List.pairwise_mergeSort (le := le)
      (fun _ _ _ hab hbc => by simpa [le] using (of_decide_eq_true hbc : _ ≤ _).trans (of_decide_eq_true hab))
      (fun a b => by simpa [le] using le_total (G.degree b) (G.degree a)) right₀
    simpa [right, le] using h
  refine ⟨p,d,hr.symm,dmax,?_,?_,?_⟩
  · intro i
    rw [root]
    by_cases hi : i.val < d
    · have h := leftGet i.succ (by simp) (by simpa using hi)
      exact iff_of_true ((leftMem _).mp (h ▸ List.getElem_mem _)) hi
    · have h := rightGet i.succ (by simpa using Nat.lt_succ_of_le (Nat.le_of_not_gt hi))
      exact iff_of_false (rightMem _ (h ▸ List.getElem_mem _)) hi
  · intro v
    change G.degree (p v) ≤ G.degree r
    rw [← hr]
    exact G.degree_le_maxDegree _
  · intro a b hab
    obtain ⟨hp, hlt, leftBlock | rightBlock⟩ := hab
    · rw [leftGet a hp (by omega), leftGet b (by omega) leftBlock]
      exact List.pairwise_iff_getElem.mp orderedL _ _ _ _ (by omega)
    · rw [rightGet a rightBlock, rightGet b (by omega)]
      exact List.pairwise_iff_getElem.mp orderedR _ _ _ _ (by omega)
def starYes (d : Nat) : Nat := 2 ^ d - 1

def starNo (k d : Nat) : Nat := (2 ^ k - 1) ^^^ starYes d

theorem starLabelled {k d : Nat} (G : SimpleGraph (Fin (k + 1)))
    (dmax : d ≤ k)
    (rootSlots : ∀ a b : Fin (k + 1), a ≠ b →
      slot (k + 1) a.val b.val < k → a = 0 ∨ b = 0)
    (ordered : ∀ i : Fin k, G.Adj 0 i.succ ↔ i.val < d) :
    labelled (k + 1) G (starYes d) (starNo k d) := by
  have hroot (i : Fin k) : slot (k + 1) 0 i.succ.val = i.val := by
    simp [slot, Fin.val_succ]
  have onRoot (a b : Fin (k + 1)) (hne : a ≠ b)
      (hsmall : slot (k + 1) a.val b.val < k) :
      G.Adj a b ↔ slot (k + 1) a.val b.val < d := by
    rcases rootSlots a b hne hsmall with h | h
    · subst a
      revert hne
      refine Fin.cases (fun h => False.elim (h rfl)) (fun i _ => ?_) b
      rw [Fin.val_zero, hroot]
      exact ordered i
    · subst b
      revert hne
      refine Fin.cases (fun h => False.elim (h rfl)) (fun i _ => ?_) a
      rw [G.adj_comm, Fin.val_zero, slot_comm (k + 1) _ 0, hroot]
      exact ordered i
  intro a b hne
  let j := slot (k + 1) a.val b.val
  refine ⟨?_, ?_⟩
  · intro hj
    have hd : j < d := by simpa [starYes, j] using hj
    exact (onRoot a b hne (lt_of_lt_of_le hd dmax)).2 hd
  · intro hj adj
    have hx : (decide (j < k) ^^ decide (j < d)) = true := by
      simpa [starNo, starYes, j] using hj
    have hk : j < k := by
      by_contra hn
      have hd : ¬ j < d := fun h => hn (lt_of_lt_of_le h dmax)
      simp [hn, hd] at hx
    have hd : j < d := (onRoot a b hne hk).1 adj
    simp [hk, hd] at hx

def RootSlots (k : Nat) : Prop :=
  ∀ a b : Fin (k+1), a ≠ b → slot (k+1) a.val b.val < k → a = 0 ∨ b = 0

theorem classify_range {k : Nat} (kpos : 0 < k) (good bad : List Nat)
    (unique : UniqueSlots (k+1)) (rootSlots : RootSlots k)
    (goodCerts : ∀ r ∈ good, Good (graph (k+1) r))
    (P : Nat → Prop)
    (trees : ∀ d : Nat, 1 ≤ d → d ≤ k → P d →
      ∃ t : Tree (k+1), check good bad d t (starYes d) (starNo k d) = true)
    (G : SimpleGraph (Fin (k+1))) [DecidableRel G.Adj]
    (hc : G.Connected) (hrange : P G.maxDegree) : Classified bad G := by
  obtain ⟨p,d,hdeg,dmax,hadj,hd,hs⟩ := sorted_root G
  let H := G.comap p
  let : DecidableRel H.Adj := decidableComap G p
  let iso : H ≃g G := Iso.comap p G
  have hcH : H.Connected := iso.connected_iff.mpr hc
  have ordered : Ordered d H := by
    refine ⟨fun v => ?_, fun a b h => ?_⟩
    · rw [← iso.degree_eq v]
      exact hd v
    · rw [← iso.degree_eq a, ← iso.degree_eq b]
      exact hs a b h
  have dpos : 1 ≤ d := by
    let a : Fin (k+1) := ⟨1, by omega⟩
    let : Nontrivial (Fin (k+1)) := nontrivial_of_ne 0 a (by intro h; have := congrArg Fin.val h; contradiction)
    exact (hcH.preconnected.degree_pos_of_nontrivial 0).trans_le (ordered.1 0)
  obtain ⟨t,ht⟩ := trees d dpos dmax (hdeg ▸ hrange)
  have orderedAdj (i : Fin k) : H.Adj 0 i.succ ↔ i.val < d := hadj i
  rcases check_sound good bad t unique goodCerts H hcH ordered _ _
      (starLabelled H dmax rootSlots orderedAdj) ht with h | ⟨m,hm,q,hq⟩
  · refine Or.inl (good_of_embedding p (fun _ _ h => h) ?_ h)
    intro a h
    calc
      G.degree (p a) = H.degree a := iso.degree_eq a
      _ ≤ 1 := h.le
  · exact Or.inr ⟨m,hm,q.trans p,hq⟩

end OMA.FDN1.Small

-- ===== Layer1.lean =====
/-!
Project FDN, H1, package G1-A, layer 1: kernel-checkable certificates of exact-load
f-dominating colourings of mask graphs (the interface for the small-graph table).

Encoding (same as H2's `Common.lean`): `edgeIdx n i j = i * (2n - i - 1) / 2 + (j - i - 1)`,
lex order; `maskGraph n m : SimpleGraph (Fin n)`; a vertex set is a bitmask.
Certificate: `d : ℕ` and `L : List (ℕ × ℕ)` of (set mask, weight numerator), weights `w / d`.
`certCol n m rnum rden fnums fden d L = true` checks: positivity; the weights sum to exactly `d`;
every vertex `v < n` has load exactly `rnum / rden` (`load·rden = rnum·d`); and is dominated with
weight at least `fnums[v] / fden` (`fnums[v]·d ≤ dom·fden`; missing entries mean demand 0).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

def edgeIdx (n i j : ℕ) : ℕ := i * (2 * n - i - 1) / 2 + (j - i - 1)

def maskAdj (n m a b : ℕ) : Bool := a != b && m.testBit (edgeIdx n (min a b) (max a b))

lemma maskAdj_comm (n m a b : ℕ) : maskAdj n m a b = maskAdj n m b a := by
  unfold maskAdj; rw [min_comm, max_comm, bne_comm]

def maskGraph (n m : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.mk (fun a b : Fin n => maskAdj n m a.1 b.1 = true)
    ⟨fun a b (h : maskAdj n m a.1 b.1 = true) => show maskAdj n m b.1 a.1 = true by
      rw [maskAdj_comm]; exact h⟩
    ⟨fun a h => by simp [maskAdj] at h⟩

instance (n m : ℕ) : DecidableRel (maskGraph n m).Adj :=
  fun a b => decEq (maskAdj n m a.1 b.1) true

def toSet (n x : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => x.testBit v.1

/-- `x` (a vertex mask) dominates `v` in the mask graph. -/
def domAtB (n m x v : ℕ) : Bool :=
  x.testBit v || (List.range n).any fun u => x.testBit u && maskAdj n m u v

/-- Total weight of the listed sets satisfying `P`. -/
def wsum (L : List (ℕ × ℕ)) (P : ℕ → Bool) : ℕ := ((L.filter fun p => P p.1).map Prod.snd).sum

def certCol (n m rnum rden : ℕ) (fnums : List ℕ) (fden d : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  0 < n && 0 < d && 0 < rden && 0 < fden && (L.map Prod.snd).sum == d &&
    (List.range n).all fun v =>
      wsum L (fun x => x.testBit v) * rden == rnum * d &&
        decide (fnums.getD v 0 * d ≤ wsum L (fun x => domAtB n m x v) * fden)

noncomputable def certW (n d : ℕ) (L : List (ℕ × ℕ)) (S : Finset (Fin n)) : ℝ :=
  (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum

lemma certW_nonneg (n d : ℕ) (L : List (ℕ × ℕ)) (S : Finset (Fin n)) : 0 ≤ certW n d L S := by
  unfold certW
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_nonneg ?_ ih
    split_ifs <;> positivity

/-- Sums of the certificate weights over any family of sets collapse onto the list. -/
lemma certW_sum_ite (n d : ℕ) (L : List (ℕ × ℕ)) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ S, (if P S then certW n d L S else 0) =
      (L.map fun p => if P (toSet n p.1) then (p.2 : ℝ) / d else 0).sum := by
  unfold certW
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    have split : ∀ S : Finset (Fin n), (if P S then (if toSet n p.1 = S then (p.2 : ℝ) / d
        else 0) + (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum else 0) =
        (if toSet n p.1 = S then (if P (toSet n p.1) then (p.2 : ℝ) / d else 0) else 0) +
        (if P S then (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum
          else 0) := by
      intro S
      by_cases h : toSet n p.1 = S
      · subst h; split_ifs <;> simp
      · simp only [h, if_false]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun S _ => split S), Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq]
    simp

lemma wsum_cast (L : List (ℕ × ℕ)) (P : ℕ → Bool) :
    ((wsum L P : ℕ) : ℝ) = (L.map fun p => if P p.1 then (p.2 : ℝ) else 0).sum := by
  unfold wsum
  induction L with
  | nil => simp
  | cons p L ih => by_cases h : P p.1 <;> simp [h, ih]

lemma list_map_div (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (d : ℝ) :
    (L.map fun p => f p / d).sum = (L.map f).sum / d := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih, add_div]

lemma domAtB_iff (n m x : ℕ) (v : Fin n) :
    domAtB n m x v.1 = true ↔ Dominates (maskGraph n m) (toSet n x) v := by
  unfold domAtB Dominates
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, toSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨u, hu, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨u, hu⟩, h1, h2⟩
  · rintro (h | ⟨u, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u.1, u.2, h1, h2⟩

/-- **Layer 1.** A checked certificate gives an exact-load f-dominating colouring of the mask
graph. Use with `(by decide)`. -/
theorem hasCol_of_cert (n m rnum rden : ℕ) (fnums : List ℕ) (fden d : ℕ) (L : List (ℕ × ℕ))
    (h : certCol n m rnum rden fnums fden d L = true) :
    HasFDomColOn (maskGraph n m) Finset.univ (fun v => (fnums.getD v.1 0 : ℝ) / fden)
      ((rnum : ℝ) / rden) := by
  simp only [certCol, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hn, hd⟩, hrd⟩, hfd⟩, hsum⟩, hv⟩ := h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrdR : (0 : ℝ) < rden := by exact_mod_cast hrd
  have hfdR : (0 : ℝ) < fden := by exact_mod_cast hfd
  refine ⟨certW n d L, certW_nonneg n d L, fun S _ => Finset.subset_univ S, ?_, ?_, ?_⟩
  · have := certW_sum_ite n d L (fun _ => True)
    simp only [if_true] at this
    rw [this, list_map_div L (fun p => (p.2 : ℝ)), div_eq_one_iff_eq hdR.ne']
    have h2 : (((L.map Prod.snd).sum : ℕ) : ℝ) = d := by exact_mod_cast hsum
    rw [← h2, Nat.cast_list_sum, List.map_map]; rfl
  · intro v _
    obtain ⟨hl, -⟩ := hv v.1 v.2
    unfold load
    rw [certW_sum_ite n d L (fun S => v ∈ S)]
    have e : (L.map fun p => if v ∈ toSet n p.1 then (p.2 : ℝ) / d else 0) =
        L.map (fun p => (if (p.1.testBit v.1 : Bool) then (p.2 : ℝ) else (0 : ℝ)) / (d : ℝ)) := by
      apply List.map_congr_left; intro p _
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    have hw := wsum_cast L (fun x => x.testBit v.1)
    rw [e, list_map_div, ← hw, div_eq_div_iff hdR.ne' hrdR.ne']
    have : ((wsum L (fun x => x.testBit v.1) * rden : ℕ) : ℝ) = ((rnum * d : ℕ) : ℝ) := by
      exact_mod_cast hl
    push_cast at this; linarith
  · intro v _
    obtain ⟨-, hdm⟩ := hv v.1 v.2
    show (fnums.getD v.1 0 : ℝ) / fden ≤ domProb (maskGraph n m) (certW n d L) v
    unfold domProb
    rw [certW_sum_ite n d L (fun S => Dominates (maskGraph n m) S v)]
    have e : (L.map fun p => if Dominates (maskGraph n m) (toSet n p.1) v then (p.2 : ℝ) / d
        else 0) = L.map (fun p => (if domAtB n m p.1 v.1 then (p.2 : ℝ) else (0 : ℝ)) /
          (d : ℝ)) := by
      apply List.map_congr_left; intro p _
      by_cases hb : domAtB n m p.1 v.1 = true
      · rw [if_pos ((domAtB_iff n m p.1 v).1 hb), if_pos hb]
      · rw [if_neg (fun h => hb ((domAtB_iff n m p.1 v).2 h))]; simp [hb]
    have hw := wsum_cast L (fun x => domAtB n m x v.1)
    rw [e, list_map_div, ← hw, div_le_div_iff₀ hfdR hdR]
    have : ((fnums.getD v.1 0 * d : ℕ) : ℝ) ≤ ((wsum L (fun x => domAtB n m x v.1) * fden : ℕ) : ℝ) := by
      exact_mod_cast hdm
    push_cast at this; linarith

end OMA.FDN1

-- ===== SmallCert.lean =====
namespace OMA.FDN1.Small

theorem sameMaskGraph (n m : Nat) : graph n m = maskGraph n m := by
  ext a b
  simp [graph, slot, maskGraph, maskAdj, edgeIdx, Fin.ext_iff]

def leafNums (n m : Nat) : List Nat :=
  List.ofFn fun a : Fin n => if degreeB (graph n m) a = 1 then 4 else 5

theorem good_of_cert (n m : Nat) (L : List (Nat × Nat))
    (hc : certCol n m 2 5 (leafNums n m) 5 5 L = true) :
    Good (graph n m) := by
  have h := hasCol_of_cert n m 2 5 (leafNums n m) 5 5 L hc
  rw [← sameMaskGraph] at h
  have hEq : (fun v : Fin n => ((leafNums n m).getD v.val 0 : ℝ) / 5) =
      leafDemand (graph n m) := by
    funext v
    have hv : v.val < (leafNums n m).length := by simpa [leafNums] using v.isLt
    rw [List.getD_eq_getElem (leafNums n m) 0 hv]
    by_cases h1 : (graph n m).degree v = 1 <;>
      norm_num [leafNums, degreeB_eq, leafDemand, h1]
  change HasFDomColOn (graph n m) Finset.univ
    (fun v => ((leafNums n m).getD v.val 0 : ℝ) / 5) (2/5) at h
  rw [hEq] at h
  exact h

def quasiNums (n d : Nat) (v : Fin n) : List Nat :=
  List.ofFn fun a : Fin n => if a = v then d else 5

theorem quasi_of_cert (n m d : Nat) (v : Fin n) (L : List (Nat × Nat))
    (h : certCol n m 2 5 (quasiNums n d v) 5 5 L = true) :
    HasFDomColOn (maskGraph n m) Finset.univ (fun a => if a = v then (d : ℝ)/5 else 1) (2/5) := by
  have hc := hasCol_of_cert n m 2 5 (quasiNums n d v) 5 5 L h
  have hEq : (fun a : Fin n => ((quasiNums n d v).getD a.val 0 : ℝ) / 5) =
      (fun a : Fin n => if a = v then (d : ℝ)/5 else 1) := by
    funext a
    have ha : a.val < (quasiNums n d v).length := by simpa [quasiNums] using a.isLt
    rw [List.getD_eq_getElem (quasiNums n d v) 0 ha]
    by_cases hv : a = v <;> norm_num [quasiNums, hv]
  change HasFDomColOn (maskGraph n m) Finset.univ
    (fun a => ((quasiNums n d v).getD a.val 0 : ℝ) / 5) (2/5) at hc
  rw [hEq] at hc
  exact hc

def tableOk (n : Nat) (L : List (Nat × List (Nat × Nat))) : Bool :=
  L.all fun (m,w) => certCol n m 2 5 (leafNums n m) 5 5 w

theorem good_in_table (n : Nat) (L : List (Nat × List (Nat × Nat)))
    (h : tableOk n L = true) : ∀ m ∈ L.map Prod.fst, Good (graph n m) := by
  intro m hm
  obtain ⟨⟨r,w⟩, hr, he⟩ := List.mem_map.mp hm
  change r = m at he
  subst m
  exact good_of_cert n r w (List.all_eq_true.mp h _ hr)

end OMA.FDN1.Small

-- ===== ClassifyUpTo6.lean =====
namespace OMA.FDN1.Small


def bad2 : List Nat := []

def certs2 : List (Nat × List (Nat × Nat)) :=
  [(1, [(0, 1), (1, 2), (2, 2)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs2_ok : tableOk 2 certs2 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots2 : UniqueSlots 2 := by
  unfold UniqueSlots
  decide +kernel

theorem roots2 : RootSlots 1 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree2d1 : Tree 2 :=
  .take 1 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree2d1_ok :
    check (certs2.map Prod.fst) bad2 1 tree2d1 (starYes 1) (starNo 1 1) = true := by
  decide +kernel

theorem classify2 (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Classified bad2 G := by
  refine classify_range (by decide : 0 < 1) (certs2.map Prod.fst) bad2
    slots2 roots2 (good_in_table 2 certs2 certs2_ok) (fun _ => True) ?_ G hc trivial
  intro d dlo dhi hp
  change True at hp
  interval_cases d
  · exact ⟨tree2d1, tree2d1_ok⟩

def bad3 : List Nat := []

def certs3 : List (Nat × List (Nat × Nat)) :=
  [(3, [(1, 2), (2, 1), (4, 1), (6, 1)]),
   (7, [(1, 2), (2, 1), (4, 1), (6, 1)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs3_ok : tableOk 3 certs3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots3 : UniqueSlots 3 := by
  unfold UniqueSlots
  decide +kernel

theorem roots3 : RootSlots 2 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree3d1 : Tree 3 :=
  .split 1 2
    (.aboveDegree 1)
    (.cut 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree3d1_ok :
    check (certs3.map Prod.fst) bad3 1 tree3d1 (starYes 1) (starNo 2 1) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree3d2 : Tree 3 :=
  .split 1 2
    (.take 7 0)
    (.take 3 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree3d2_ok :
    check (certs3.map Prod.fst) bad3 2 tree3d2 (starYes 2) (starNo 2 2) = true := by
  decide +kernel

theorem classify3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Classified bad3 G := by
  refine classify_range (by decide : 0 < 2) (certs3.map Prod.fst) bad3
    slots3 roots3 (good_in_table 3 certs3 certs3_ok) (fun _ => True) ?_ G hc trivial
  intro d dlo dhi hp
  change True at hp
  interval_cases d
  · exact ⟨tree3d1, tree3d1_ok⟩
  · exact ⟨tree3d2, tree3d2_ok⟩

def bad4 : List Nat := [45]

def certs4 : List (Nat × List (Nat × Nat)) :=
  [(13, [(1, 1), (2, 1), (3, 1), (12, 2)]),
   (47, [(1, 2), (6, 1), (10, 1), (12, 1)]),
   (52, [(3, 1), (4, 1), (7, 1), (8, 2)]),
   (60, [(2, 1), (3, 1), (5, 1), (8, 1), (12, 1)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs4_ok : tableOk 4 certs4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots4 : UniqueSlots 4 := by
  unfold UniqueSlots
  decide +kernel

theorem roots4 : RootSlots 3 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree4d1 : Tree 4 :=
  .split 2 3
    (.split 1 2
      (.aboveDegree 1)
      (.split 1 3
        (.aboveDegree 1)
        (.cut 3)))
    (.split 1 2
      (.aboveDegree 1)
      (.cut 11))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree4d1_ok :
    check (certs4.map Prod.fst) bad4 1 tree4d1 (starYes 1) (starNo 3 1) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree4d2 : Tree 4 :=
  .split 1 3
    (.split 2 3
      (.split 1 2
        (.aboveDegree 1)
        (.exception 45 26))
      (.split 1 2
        (.aboveDegree 1)
        (.take 13 26)))
    (.split 2 3
      (.split 1 2
        (.aboveDegree 2)
        (.outOfOrder 1 2))
      (.cut 7))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree4d2_ok :
    check (certs4.map Prod.fst) bad4 2 tree4d2 (starYes 2) (starNo 3 2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree4d3 : Tree 4 :=
  .split 1 2
    (.split 1 3
      (.take 47 17)
      (.split 2 3
        (.outOfOrder 1 2)
        (.take 60 24)))
    (.split 1 3
      (.split 2 3
        (.outOfOrder 1 3)
        (.outOfOrder 2 3))
      (.split 2 3
        (.outOfOrder 1 2)
        (.take 52 33816)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree4d3_ok :
    check (certs4.map Prod.fst) bad4 3 tree4d3 (starYes 3) (starNo 3 3) = true := by
  decide +kernel

theorem classify4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Classified bad4 G := by
  refine classify_range (by decide : 0 < 3) (certs4.map Prod.fst) bad4
    slots4 roots4 (good_in_table 4 certs4 certs4_ok) (fun _ => True) ?_ G hc trivial
  intro d dlo dhi hp
  change True at hp
  interval_cases d
  · exact ⟨tree4d1, tree4d1_ok⟩
  · exact ⟨tree4d2, tree4d2_ok⟩
  · exact ⟨tree4d3, tree4d3_ok⟩

def bad5 : List Nat := [413]

def certs5 : List (Nat × List (Nat × Nat)) :=
  [(153, [(3, 1), (9, 1), (10, 1), (20, 2)]),
   (481, [(5, 2), (10, 1), (18, 1), (24, 1)]),
   (665, [(5, 1), (9, 1), (10, 1), (18, 1), (20, 1)]),
   (680, [(3, 1), (8, 1), (9, 1), (20, 1), (22, 1)]),
   (696, [(3, 1), (5, 1), (8, 1), (20, 1), (26, 1)]),
   (840, [(3, 1), (13, 1), (14, 1), (16, 2)]),
   (968, [(7, 1), (10, 1), (13, 1), (16, 2)]),
   (969, [(7, 1), (9, 1), (10, 1), (16, 1), (20, 1)]),
   (1004, [(7, 1), (10, 1), (13, 1), (16, 2)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs5_ok : tableOk 5 certs5 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots5 : UniqueSlots 5 := by
  unfold UniqueSlots
  decide +kernel

theorem roots5 : RootSlots 4 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree5d1 : Tree 5 :=
  .split 2 3
    (.split 2 4
      (.aboveDegree 2)
      (.split 3 4
        (.aboveDegree 3)
        (.split 1 2
          (.aboveDegree 1)
          (.split 1 3
            (.aboveDegree 1)
            (.cut 19)))))
    (.split 2 4
      (.split 3 4
        (.aboveDegree 4)
        (.split 1 2
          (.aboveDegree 1)
          (.split 1 3
            (.aboveDegree 1)
            (.cut 23))))
      (.split 3 4
        (.split 1 2
          (.aboveDegree 1)
          (.cut 27))
        (.split 1 2
          (.aboveDegree 1)
          (.cut 27))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree5d1_ok :
    check (certs5.map Prod.fst) bad5 1 tree5d1 (starYes 1) (starNo 4 1) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree5d2 : Tree 5 :=
  .split 3 4
    (.split 1 3
      (.split 2 4
        (.take 665 1698)
        (.split 1 4
          (.aboveDegree 1)
          (.split 1 2
            (.aboveDegree 1)
            (.split 2 3
              (.aboveDegree 3)
              (.take 153 1698)))))
      (.split 1 4
        (.split 2 3
          (.take 665 34)
          (.outOfOrder 3 4))
        (.split 1 2
          (.split 2 3
            (.aboveDegree 2)
            (.split 2 4
              (.aboveDegree 2)
              (.cut 7)))
          (.split 2 3
            (.outOfOrder 1 2)
            (.split 2 4
              (.outOfOrder 1 2)
              (.cut 7))))))
    (.split 1 3
      (.split 2 4
        (.split 1 4
          (.aboveDegree 1)
          (.split 2 3
            (.aboveDegree 2)
            (.take 153 547)))
        (.split 2 3
          (.split 1 4
            (.aboveDegree 1)
            (.cut 15))
          (.split 1 2
            (.aboveDegree 1)
            (.split 1 4
              (.aboveDegree 1)
              (.cut 15)))))
      (.split 1 4
        (.split 2 3
          (.split 2 4
            (.aboveDegree 2)
            (.take 153 8))
          (.cut 23))
        (.split 1 2
          (.split 2 3
            (.aboveDegree 2)
            (.cut 23))
          (.split 2 3
            (.outOfOrder 1 2)
            (.cut 23)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree5d2_ok :
    check (certs5.map Prod.fst) bad5 2 tree5d2 (starYes 2) (starNo 4 2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree5d3 : Tree 5 :=
  .split 1 4
    (.split 2 4
      (.split 1 3
        (.take 665 71755)
        (.split 2 3
          (.take 665 2195)
          (.split 3 4
            (.split 1 2
              (.take 665 1123)
              (.exception 413 2195))
            (.take 481 98402))))
      (.split 3 4
        (.split 1 2
          (.take 665 1123)
          (.split 2 3
            (.outOfOrder 2 3)
            (.outOfOrder 2 3)))
        (.split 2 3
          (.take 696 8459841)
          (.split 1 2
            (.split 1 3
              (.aboveDegree 1)
              (.take 153 1123))
            (.split 1 3
              (.outOfOrder 2 3)
              (.take 680 8459841))))))
    (.split 2 4
      (.split 3 4
        (.split 1 2
          (.take 665 35)
          (.split 1 3
            (.outOfOrder 1 3)
            (.outOfOrder 1 2)))
        (.split 1 3
          (.take 696 132738)
          (.split 1 2
            (.outOfOrder 1 2)
            (.outOfOrder 1 2))))
      (.split 1 2
        (.split 3 4
          (.take 696 2051)
          (.cut 15))
        (.split 1 3
          (.split 2 3
            (.outOfOrder 1 3)
            (.outOfOrder 2 3))
          (.split 2 3
            (.outOfOrder 1 2)
            (.split 3 4
              (.outOfOrder 1 3)
              (.cut 15))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree5d3_ok :
    check (certs5.map Prod.fst) bad5 3 tree5d3 (starYes 3) (starNo 4 3) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree5d4 : Tree 5 :=
  .split 1 2
    (.split 3 4
      (.take 969 2164256)
      (.split 1 3
        (.split 1 4
          (.take 1004 4298753)
          (.split 2 4
            (.take 665 1610)
            (.take 481 8393363)))
        (.split 2 3
          (.split 1 4
            (.take 665 25)
            (.outOfOrder 1 2))
          (.split 1 4
            (.outOfOrder 3 4)
            (.split 2 4
              (.outOfOrder 1 2)
              (.take 968 6427280))))))
    (.split 1 3
      (.split 2 4
        (.take 969 34336)
        (.split 2 3
          (.outOfOrder 2 3)
          (.outOfOrder 2 3)))
      (.split 1 4
        (.split 2 3
          (.take 969 544)
          (.split 2 4
            (.outOfOrder 1 4)
            (.outOfOrder 2 4)))
        (.split 2 3
          (.outOfOrder 1 2)
          (.split 2 4
            (.outOfOrder 1 2)
            (.split 3 4
              (.outOfOrder 1 3)
              (.take 840 2164256))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree5d4_ok :
    check (certs5.map Prod.fst) bad5 4 tree5d4 (starYes 4) (starNo 4 4) = true := by
  decide +kernel

theorem classify5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Classified bad5 G := by
  refine classify_range (by decide : 0 < 4) (certs5.map Prod.fst) bad5
    slots5 roots5 (good_in_table 5 certs5 certs5_ok) (fun _ => True) ?_ G hc trivial
  intro d dlo dhi hp
  change True at hp
  interval_cases d
  · exact ⟨tree5d1, tree5d1_ok⟩
  · exact ⟨tree5d2, tree5d2_ok⟩
  · exact ⟨tree5d3, tree5d3_ok⟩
  · exact ⟨tree5d4, tree5d4_ok⟩

def bad6 : List Nat := []

def certs6 : List (Nat × List (Nat × Nat)) :=
  [(126, [(5, 1), (9, 1), (12, 1), (50, 2)]),
   (929, [(2, 1), (6, 1), (21, 1), (41, 1), (56, 1)]),
   (1752, [(9, 2), (20, 1), (38, 1), (50, 1)]),
   (4696, [(3, 1), (5, 1), (22, 1), (40, 1), (56, 1)]),
   (4728, [(5, 2), (24, 1), (42, 1), (50, 1)]),
   (4905, [(5, 1), (10, 1), (18, 1), (41, 1), (52, 1)]),
   (5304, [(5, 1), (17, 1), (18, 1), (42, 1), (44, 1)]),
   (9313, [(2, 1), (13, 1), (26, 1), (36, 1), (49, 1)]),
   (12295, [(9, 1), (14, 1), (17, 1), (36, 1), (50, 1)]),
   (12857, [(5, 1), (9, 1), (10, 1), (50, 1), (52, 1)]),
   (13010, [(12, 1), (17, 2), (38, 1), (42, 1)]),
   (15426, [(9, 2), (22, 1), (36, 1), (50, 1)]),
   (15768, [(15, 1), (17, 1), (18, 1), (36, 1), (40, 1)]),
   (16927, [(5, 1), (17, 1), (20, 1), (42, 2)]),
   (21009, [(9, 1), (17, 1), (22, 1), (36, 1), (42, 1)]),
   (21041, [(9, 1), (19, 1), (26, 1), (36, 2)]),
   (23202, [(14, 1), (17, 2), (36, 1), (42, 1)]),
   (26896, [(15, 1), (21, 1), (26, 1), (32, 2)]),
   (28679, [(12, 1), (17, 2), (34, 1), (46, 1)]),
   (28711, [(10, 1), (13, 1), (18, 1), (33, 1), (52, 1)]),
   (30992, [(11, 1), (15, 1), (20, 1), (32, 1), (48, 1)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs6_ok : tableOk 6 certs6 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots6 : UniqueSlots 6 := by
  unfold UniqueSlots
  decide +kernel

theorem roots6 : RootSlots 5 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree6d1 : Tree 6 :=
  .split 2 3
    (.split 4 5
      (.split 2 4
        (.aboveDegree 2)
        (.split 2 5
          (.aboveDegree 2)
          (.split 1 2
            (.aboveDegree 1)
            (.split 1 4
              (.aboveDegree 1)
              (.split 1 5
                (.aboveDegree 1)
                (.split 1 3
                  (.aboveDegree 1)
                  (.cut 3)))))))
      (.split 2 4
        (.aboveDegree 2)
        (.split 2 5
          (.aboveDegree 2)
          (.split 3 4
            (.aboveDegree 3)
            (.split 3 5
              (.aboveDegree 3)
              (.split 1 2
                (.aboveDegree 1)
                (.split 1 3
                  (.aboveDegree 1)
                  (.cut 51))))))))
    (.split 2 4
      (.split 3 5
        (.split 2 5
          (.aboveDegree 2)
          (.split 1 2
            (.aboveDegree 1)
            (.split 1 3
              (.aboveDegree 1)
              (.split 1 5
                (.aboveDegree 1)
                (.split 1 4
                  (.aboveDegree 1)
                  (.cut 3))))))
        (.split 2 5
          (.aboveDegree 2)
          (.split 3 4
            (.aboveDegree 4)
            (.split 4 5
              (.aboveDegree 4)
              (.split 1 2
                (.aboveDegree 1)
                (.split 1 4
                  (.aboveDegree 1)
                  (.cut 43)))))))
      (.split 2 5
        (.split 3 4
          (.split 1 2
            (.aboveDegree 1)
            (.split 1 3
              (.aboveDegree 1)
              (.split 1 4
                (.aboveDegree 1)
                (.split 1 5
                  (.aboveDegree 1)
                  (.cut 3)))))
          (.split 3 5
            (.aboveDegree 5)
            (.split 4 5
              (.aboveDegree 5)
              (.split 1 2
                (.aboveDegree 1)
                (.split 1 5
                  (.aboveDegree 1)
                  (.cut 27))))))
        (.split 3 4
          (.split 3 5
            (.aboveDegree 3)
            (.split 4 5
              (.aboveDegree 4)
              (.split 1 3
                (.aboveDegree 1)
                (.split 1 4
                  (.aboveDegree 1)
                  (.cut 39)))))
          (.split 3 5
            (.split 4 5
              (.aboveDegree 5)
              (.split 1 3
                (.aboveDegree 1)
                (.split 1 5
                  (.aboveDegree 1)
                  (.cut 23))))
            (.split 4 5
              (.split 1 4
                (.aboveDegree 1)
                (.split 1 5
                  (.aboveDegree 1)
                  (.cut 15)))
              (.split 1 2
                (.aboveDegree 1)
                (.cut 59)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree6d1_ok :
    check (certs6.map Prod.fst) bad6 1 tree6d1 (starYes 1) (starNo 5 1) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree6d2 : Tree 6 :=
  .split 3 4
    (.split 3 5
      (.split 4 5
        (.split 1 2
          (.split 1 3
            (.aboveDegree 1)
            (.split 1 4
              (.aboveDegree 1)
              (.split 1 5
                (.aboveDegree 1)
                (.split 2 3
                  (.aboveDegree 2)
                  (.split 2 4
                    (.aboveDegree 2)
                    (.split 2 5
                      (.aboveDegree 2)
                      (.cut 7)))))))
          (.split 1 3
            (.aboveDegree 3)
            (.split 1 4
              (.aboveDegree 4)
              (.split 1 5
                (.aboveDegree 5)
                (.split 2 3
                  (.aboveDegree 3)
                  (.split 2 4
                    (.aboveDegree 4)
                    (.split 2 5
                      (.aboveDegree 5)
                      (.cut 7))))))))
        (.split 1 4
          (.split 2 5
            (.take 21041 2218)
            (.split 1 5
              (.aboveDegree 1)
              (.split 1 2
                (.aboveDegree 1)
                (.split 2 3
                  (.aboveDegree 3)
                  (.split 2 4
                    (.aboveDegree 4)
                    (.take 21009 1129))))))
          (.split 1 5
            (.split 2 4
              (.take 21041 42)
              (.outOfOrder 4 5))
            (.split 2 4
              (.split 2 5
                (.aboveDegree 2)
                (.split 1 2
                  (.aboveDegree 2)
                  (.split 1 3
                    (.aboveDegree 3)
                    (.outOfOrder 1 2))))
              (.split 2 5
                (.outOfOrder 4 5)
                (.split 1 2
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 2 3
                      (.aboveDegree 2)
                      (.cut 7)))
                  (.split 1 3
                    (.aboveDegree 3)
                    (.split 2 3
                      (.aboveDegree 3)
                      (.cut 7)))))))))
      (.split 4 5
        (.split 1 3
          (.split 2 5
            (.take 21041 108714)
            (.split 1 5
              (.aboveDegree 1)
              (.split 1 2
                (.aboveDegree 1)
                (.split 2 3
                  (.aboveDegree 3)
                  (.split 2 4
                    (.aboveDegree 4)
                    (.take 21009 72291))))))
          (.split 1 5
            (.split 2 3
              (.take 21041 2723)
              (.outOfOrder 3 4))
            (.split 2 3
              (.split 2 5
                (.aboveDegree 2)
                (.split 1 2
                  (.aboveDegree 2)
                  (.split 1 4
                    (.aboveDegree 4)
                    (.outOfOrder 1 2))))
              (.outOfOrder 3 4))))
        (.split 1 5
          (.split 2 5
            (.split 1 3
              (.aboveDegree 1)
              (.split 2 3
                (.aboveDegree 2)
                (.outOfOrder 3 5)))
            (.split 2 3
              (.split 1 4
                (.aboveDegree 1)
                (.split 2 4
                  (.aboveDegree 2)
                  (.take 21009 6429320)))
              (.split 2 4
                (.split 1 3
                  (.aboveDegree 1)
                  (.outOfOrder 3 4))
                (.split 1 2
                  (.aboveDegree 1)
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 1 4
                      (.aboveDegree 1)
                      (.cut 39)))))))
          (.split 1 3
            (.split 2 4
              (.split 2 5
                (.aboveDegree 2)
                (.cut 31))
              (.split 2 5
                (.split 1 4
                  (.aboveDegree 1)
                  (.take 21009 411476993))
                (.cut 31)))
            (.split 1 4
              (.split 2 3
                (.split 2 5
                  (.aboveDegree 2)
                  (.cut 31))
                (.outOfOrder 3 4))
              (.split 1 2
                (.split 2 3
                  (.aboveDegree 2)
                  (.split 2 4
                    (.aboveDegree 2)
                    (.cut 39)))
                (.split 2 3
                  (.outOfOrder 1 2)
                  (.split 2 4
                    (.outOfOrder 1 2)
                    (.cut 39)))))))))
    (.split 3 5
      (.split 4 5
        (.split 1 3
          (.split 2 4
            (.take 21041 1706)
            (.split 1 4
              (.aboveDegree 1)
              (.outOfOrder 4 5)))
          (.split 1 4
            (.split 2 3
              (.take 21041 142042)
              (.outOfOrder 3 4))
            (.split 2 3
              (.split 2 4
                (.aboveDegree 2)
                (.outOfOrder 4 5))
              (.outOfOrder 3 5))))
        (.split 1 4
          (.split 2 4
            (.split 1 3
              (.aboveDegree 1)
              (.split 2 3
                (.aboveDegree 2)
                (.outOfOrder 3 4)))
            (.split 2 3
              (.split 1 5
                (.aboveDegree 1)
                (.split 2 5
                  (.aboveDegree 2)
                  (.take 21009 413540866)))
              (.split 2 5
                (.outOfOrder 4 5)
                (.split 1 2
                  (.aboveDegree 1)
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 1 5
                      (.aboveDegree 1)
                      (.cut 23)))))))
          (.split 1 3
            (.split 2 4
              (.split 1 5
                (.aboveDegree 1)
                (.split 2 5
                  (.aboveDegree 2)
                  (.take 21009 6461584)))
              (.cut 47))
            (.split 1 5
              (.outOfOrder 4 5)
              (.split 1 2
                (.split 2 3
                  (.aboveDegree 2)
                  (.split 2 5
                    (.aboveDegree 2)
                    (.cut 23)))
                (.split 2 3
                  (.outOfOrder 1 2)
                  (.split 2 5
                    (.outOfOrder 1 2)
                    (.cut 23))))))))
      (.split 4 5
        (.split 1 3
          (.split 2 3
            (.split 1 4
              (.aboveDegree 1)
              (.split 2 4
                (.aboveDegree 2)
                (.split 1 5
                  (.aboveDegree 1)
                  (.split 2 5
                    (.aboveDegree 2)
                    (.cut 15)))))
            (.split 2 4
              (.outOfOrder 3 4)
              (.split 2 5
                (.outOfOrder 3 5)
                (.split 1 2
                  (.aboveDegree 1)
                  (.split 1 4
                    (.aboveDegree 1)
                    (.split 1 5
                      (.aboveDegree 1)
                      (.cut 15)))))))
          (.split 1 4
            (.outOfOrder 3 4)
            (.split 1 5
              (.outOfOrder 3 5)
              (.split 1 2
                (.split 2 4
                  (.aboveDegree 2)
                  (.split 2 5
                    (.aboveDegree 2)
                    (.cut 15)))
                (.split 2 4
                  (.outOfOrder 1 2)
                  (.split 2 5
                    (.outOfOrder 1 2)
                    (.cut 15)))))))
        (.split 1 3
          (.split 2 4
            (.split 1 5
              (.aboveDegree 1)
              (.split 1 4
                (.aboveDegree 1)
                (.split 2 3
                  (.aboveDegree 2)
                  (.split 2 5
                    (.aboveDegree 2)
                    (.cut 31)))))
            (.split 2 5
              (.split 1 5
                (.aboveDegree 1)
                (.split 2 3
                  (.aboveDegree 2)
                  (.split 1 4
                    (.aboveDegree 1)
                    (.cut 47))))
              (.split 2 3
                (.split 1 4
                  (.aboveDegree 1)
                  (.cut 47))
                (.split 1 2
                  (.aboveDegree 1)
                  (.split 1 4
                    (.aboveDegree 1)
                    (.cut 47))))))
          (.split 1 4
            (.split 2 5
              (.split 1 5
                (.aboveDegree 1)
                (.split 2 4
                  (.aboveDegree 2)
                  (.split 2 3
                    (.aboveDegree 2)
                    (.cut 55))))
              (.split 2 4
                (.outOfOrder 3 4)
                (.split 2 3
                  (.split 1 5
                    (.aboveDegree 1)
                    (.cut 31))
                  (.cut 55))))
            (.split 1 5
              (.split 2 5
                (.outOfOrder 3 5)
                (.split 2 3
                  (.split 2 4
                    (.aboveDegree 2)
                    (.cut 47))
                  (.cut 55)))
              (.split 1 2
                (.split 2 3
                  (.aboveDegree 2)
                  (.cut 55))
                (.split 2 3
                  (.outOfOrder 1 2)
                  (.cut 55))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree6d2_ok :
    check (certs6.map Prod.fst) bad6 2 tree6d2 (starYes 2) (starNo 5 2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree6d3 : Tree 6 :=
  .split 4 5
    (.split 1 4
      (.split 2 5
        (.split 1 3
          (.take 21041 4626635)
          (.split 2 3
            (.take 21041 2219)
            (.split 3 4
              (.take 12857 4626635)
              (.split 3 5
                (.take 12857 2219)
                (.take 4905 555)))))
        (.split 3 5
          (.split 1 2
            (.take 21041 71915)
            (.split 2 3
              (.take 21041 142042)
              (.split 2 4
                (.take 12857 105121)
                (.outOfOrder 2 3))))
          (.split 2 3
            (.split 1 5
              (.take 28711 1113)
              (.take 4728 8459841))
            (.split 1 5
              (.split 1 2
                (.aboveDegree 1)
                (.split 2 4
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 3 4
                      (.aboveDegree 4)
                      (.take 4728 174291)))
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 3 4
                      (.outOfOrder 2 3)
                      (.take 28679 1113)))))
              (.split 1 2
                (.split 1 3
                  (.aboveDegree 1)
                  (.split 3 4
                    (.take 4905 2229890)
                    (.take 21009 105121)))
                (.split 2 4
                  (.split 1 3
                    (.take 4905 34819)
                    (.split 3 4
                      (.aboveDegree 4)
                      (.take 15426 413411466)))
                  (.split 1 3
                    (.outOfOrder 2 3)
                    (.split 3 4
                      (.outOfOrder 2 3)
                      (.take 4696 8459841)))))))))
      (.split 1 5
        (.split 2 4
          (.split 1 3
            (.take 21041 71787)
            (.split 2 3
              (.take 21041 174291)
              (.split 3 4
                (.take 12857 174291)
                (.split 3 5
                  (.outOfOrder 4 5)
                  (.take 4905 35051)))))
          (.split 3 4
            (.split 1 2
              (.take 21041 1131)
              (.split 2 3
                (.take 21041 2723)
                (.split 2 5
                  (.outOfOrder 4 5)
                  (.outOfOrder 2 3))))
            (.outOfOrder 4 5)))
        (.split 1 2
          (.split 3 4
            (.split 2 5
              (.take 21041 43)
              (.split 3 5
                (.take 28711 0)
                (.take 4728 2051)))
            (.split 3 5
              (.split 2 4
                (.take 21041 2283)
                (.outOfOrder 4 5))
              (.split 2 4
                (.split 2 5
                  (.aboveDegree 2)
                  (.split 1 3
                    (.take 1752 131146)
                    (.outOfOrder 1 2)))
                (.split 2 5
                  (.outOfOrder 4 5)
                  (.cut 15)))))
          (.split 1 3
            (.split 2 4
              (.split 2 5
                (.outOfOrder 1 2)
                (.split 3 5
                  (.outOfOrder 1 3)
                  (.take 4728 132738)))
              (.split 2 5
                (.split 3 4
                  (.outOfOrder 1 3)
                  (.outOfOrder 4 5))
                (.split 2 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 2 3))))
            (.split 2 4
              (.outOfOrder 1 2)
              (.split 2 5
                (.outOfOrder 1 2)
                (.split 2 3
                  (.outOfOrder 1 2)
                  (.split 3 4
                    (.outOfOrder 1 3)
                    (.split 3 5
                      (.outOfOrder 1 3)
                      (.cut 15))))))))))
    (.split 1 4
      (.split 2 5
        (.split 3 4
          (.split 1 5
            (.take 21041 72267)
            (.split 3 5
              (.take 21041 2218)
              (.take 1752 67104)))
          (.split 3 5
            (.split 2 4
              (.take 21041 140523)
              (.outOfOrder 4 5))
            (.split 1 5
              (.split 2 4
                (.split 1 3
                  (.aboveDegree 1)
                  (.split 2 3
                    (.aboveDegree 2)
                    (.take 1752 8823507)))
                (.outOfOrder 4 5))
              (.split 2 4
                (.split 1 3
                  (.take 4905 71755)
                  (.split 2 3
                    (.aboveDegree 2)
                    (.take 21009 105105)))
                (.split 1 3
                  (.take 21009 2230931)
                  (.split 2 3
                    (.take 21009 4364299)
                    (.take 9313 98378)))))))
        (.split 3 5
          (.split 2 4
            (.split 1 5
              (.take 21041 4592363)
              (.take 1752 1568))
            (.split 1 5
              (.split 3 4
                (.split 1 2
                  (.aboveDegree 1)
                  (.outOfOrder 2 3))
                (.outOfOrder 4 5))
              (.split 3 4
                (.split 1 2
                  (.take 4905 1634)
                  (.outOfOrder 2 3))
                (.split 1 2
                  (.take 21009 34858)
                  (.split 2 3
                    (.outOfOrder 2 3)
                    (.outOfOrder 2 3))))))
          (.split 2 4
            (.split 1 5
              (.split 1 3
                (.aboveDegree 1)
                (.split 2 3
                  (.take 4728 538)
                  (.split 3 4
                    (.take 1752 33816)
                    (.take 21009 1642))))
              (.cut 31))
            (.split 3 4
              (.split 1 2
                (.split 1 5
                  (.aboveDegree 1)
                  (.cut 31))
                (.split 2 3
                  (.outOfOrder 2 3)
                  (.outOfOrder 2 3)))
              (.split 2 3
                (.split 1 5
                  (.take 28679 142778579)
                  (.cut 31))
                (.split 1 2
                  (.split 1 3
                    (.aboveDegree 1)
                    (.split 1 5
                      (.aboveDegree 1)
                      (.cut 31)))
                  (.split 1 3
                    (.outOfOrder 2 3)
                    (.split 1 5
                      (.take 12295 1113)
                      (.cut 31)))))))))
      (.split 1 5
        (.split 2 4
          (.split 3 4
            (.split 2 5
              (.take 21041 2707)
              (.split 3 5
                (.take 21041 42)
                (.take 1752 2164256)))
            (.split 3 5
              (.outOfOrder 4 5)
              (.split 2 5
                (.outOfOrder 4 5)
                (.split 1 3
                  (.take 21009 144843971)
                  (.split 2 3
                    (.take 21009 277250755)
                    (.take 9313 6296236))))))
          (.split 2 5
            (.outOfOrder 4 5)
            (.split 3 5
              (.outOfOrder 4 5)
              (.split 2 3
                (.split 3 4
                  (.take 21009 6429320)
                  (.cut 47))
                (.split 3 4
                  (.split 1 2
                    (.take 21009 2263170)
                    (.outOfOrder 2 3))
                  (.cut 47))))))
        (.split 2 4
          (.split 3 5
            (.split 2 5
              (.split 3 4
                (.split 1 2
                  (.aboveDegree 2)
                  (.outOfOrder 1 2))
                (.outOfOrder 4 5))
              (.split 3 4
                (.split 1 2
                  (.take 4905 104593)
                  (.outOfOrder 1 3))
                (.split 1 2
                  (.take 21009 4332033)
                  (.split 1 3
                    (.outOfOrder 1 3)
                    (.outOfOrder 1 2)))))
            (.split 3 4
              (.split 1 2
                (.split 2 5
                  (.aboveDegree 2)
                  (.cut 31))
                (.split 1 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 1 2)))
              (.split 1 3
                (.split 2 5
                  (.take 28679 4332035)
                  (.cut 31))
                (.split 1 2
                  (.outOfOrder 1 2)
                  (.outOfOrder 1 2)))))
          (.split 2 5
            (.split 3 5
              (.outOfOrder 4 5)
              (.split 1 3
                (.split 3 4
                  (.take 21009 411476993)
                  (.cut 47))
                (.split 3 4
                  (.split 1 2
                    (.outOfOrder 1 2)
                    (.outOfOrder 1 2))
                  (.cut 47))))
            (.split 1 2
              (.split 3 4
                (.split 3 5
                  (.take 28679 100458)
                  (.cut 31))
                (.cut 47))
              (.split 1 3
                (.split 2 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 2 3))
                (.split 2 3
                  (.outOfOrder 1 2)
                  (.split 3 4
                    (.outOfOrder 1 3)
                    (.cut 47)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree6d3_ok :
    check (certs6.map Prod.fst) bad6 3 tree6d3 (starYes 3) (starNo 5 3) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree6d4 : Tree 6 :=
  .split 1 5
    (.split 2 5
      (.split 3 4
        (.take 13010 10588802)
        (.split 1 3
          (.split 1 4
            (.take 12857 4625116)
            (.split 2 4
              (.take 21041 6597268)
              (.split 4 5
                (.take 12857 6597268)
                (.take 4905 4200044))))
          (.split 2 3
            (.split 1 4
              (.take 21041 105036)
              (.split 2 4
                (.outOfOrder 1 2)
                (.split 4 5
                  (.take 12857 105036)
                  (.take 4905 34476))))
            (.split 3 5
              (.split 1 4
                (.take 12857 135851)
                (.split 2 4
                  (.take 12857 2155)
                  (.split 4 5
                    (.take 15768 2164256)
                    (.take 23202 8398059))))
              (.split 1 4
                (.outOfOrder 3 4)
                (.split 2 4
                  (.outOfOrder 3 4)
                  (.split 4 5
                    (.outOfOrder 3 4)
                    (.take 126 10790108))))))))
      (.split 3 5
        (.split 2 4
          (.take 13010 164931)
          (.split 1 2
            (.split 1 4
              (.take 12857 105108)
              (.split 3 4
                (.take 21041 72412)
                (.split 4 5
                  (.take 12857 72412)
                  (.take 4905 268802636))))
            (.split 2 3
              (.outOfOrder 2 3)
              (.outOfOrder 2 3))))
        (.split 4 5
          (.split 2 3
            (.take 13010 10555612)
            (.split 1 2
              (.split 1 3
                (.take 12857 8823507)
                (.split 3 4
                  (.outOfOrder 3 4)
                  (.outOfOrder 3 4)))
              (.split 2 4
                (.outOfOrder 2 4)
                (.outOfOrder 2 4))))
          (.split 2 3
            (.split 1 4
              (.take 4728 33816)
              (.split 2 4
                (.take 1752 2197648)
                (.split 3 4
                  (.take 1752 33824)
                  (.take 5304 2164256))))
            (.split 2 4
              (.split 1 3
                (.take 4728 2164739)
                (.split 3 4
                  (.outOfOrder 3 4)
                  (.outOfOrder 3 4)))
              (.split 3 4
                (.split 1 2
                  (.take 4728 34338)
                  (.outOfOrder 2 3))
                (.split 1 2
                  (.split 1 3
                    (.split 1 4
                      (.aboveDegree 1)
                      (.take 15426 8556683))
                    (.split 1 4
                      (.outOfOrder 3 4)
                      (.take 4696 34338)))
                  (.split 1 3
                    (.outOfOrder 2 3)
                    (.split 1 4
                      (.outOfOrder 2 4)
                      (.take 929 4201180))))))))))
    (.split 2 5
      (.split 3 5
        (.split 1 4
          (.take 13010 2563)
          (.split 1 2
            (.split 2 4
              (.outOfOrder 1 2)
              (.split 3 4
                (.take 21041 2780)
                (.split 4 5
                  (.take 12857 2780)
                  (.take 4905 2206356))))
            (.split 1 3
              (.outOfOrder 1 3)
              (.outOfOrder 1 2))))
        (.split 4 5
          (.split 1 3
            (.take 13010 164060)
            (.split 1 2
              (.split 2 3
                (.outOfOrder 1 2)
                (.split 3 4
                  (.outOfOrder 3 4)
                  (.outOfOrder 3 4)))
              (.split 1 4
                (.outOfOrder 1 4)
                (.outOfOrder 1 2))))
          (.split 1 3
            (.split 1 4
              (.take 1752 67168)
              (.split 2 4
                (.take 4728 1048)
                (.split 3 4
                  (.take 1752 1056)
                  (.take 5304 67104))))
            (.split 1 4
              (.split 2 3
                (.take 4728 67587)
                (.split 3 4
                  (.outOfOrder 3 4)
                  (.outOfOrder 3 4)))
              (.split 3 4
                (.split 1 2
                  (.outOfOrder 1 2)
                  (.outOfOrder 1 2))
                (.split 1 2
                  (.outOfOrder 1 2)
                  (.outOfOrder 1 2)))))))
      (.split 3 5
        (.split 4 5
          (.split 1 2
            (.take 13010 10592404)
            (.split 1 3
              (.split 2 3
                (.outOfOrder 1 3)
                (.outOfOrder 2 3))
              (.split 1 4
                (.outOfOrder 1 4)
                (.outOfOrder 1 3))))
          (.split 1 2
            (.split 1 4
              (.take 1752 6363208)
              (.split 2 4
                (.take 1752 100496)
                (.split 3 4
                  (.take 4728 24)
                  (.take 5304 1568))))
            (.split 1 4
              (.split 2 3
                (.take 4728 1570)
                (.split 2 4
                  (.outOfOrder 2 4)
                  (.outOfOrder 2 3)))
              (.split 2 4
                (.split 1 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 1 2))
                (.split 1 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 1 3))))))
        (.split 1 2
          (.split 4 5
            (.split 1 3
              (.take 1752 132185)
              (.split 2 3
                (.take 1752 2074)
                (.split 3 4
                  (.outOfOrder 3 4)
                  (.outOfOrder 3 4))))
            (.cut 31))
          (.split 1 3
            (.split 2 4
              (.split 4 5
                (.take 4728 132738)
                (.cut 31))
              (.split 4 5
                (.split 2 3
                  (.outOfOrder 2 3)
                  (.outOfOrder 2 3))
                (.cut 31)))
            (.split 2 3
              (.split 1 4
                (.split 4 5
                  (.outOfOrder 1 4)
                  (.cut 31))
                (.outOfOrder 1 2))
              (.split 1 4
                (.split 2 4
                  (.outOfOrder 1 4)
                  (.outOfOrder 2 4))
                (.split 2 4
                  (.outOfOrder 1 2)
                  (.split 3 4
                    (.outOfOrder 1 3)
                    (.split 4 5
                      (.outOfOrder 1 4)
                      (.cut 31))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree6d4_ok :
    check (certs6.map Prod.fst) bad6 4 tree6d4 (starYes 4) (starNo 5 4) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree6d5 : Tree 6 :=
  .split 1 2
    (.split 3 4
      (.split 1 5
        (.take 13010 536)
        (.split 2 5
          (.take 13010 67144)
          (.split 3 5
            (.take 13010 1570)
            (.split 4 5
              (.take 13010 132738)
              (.take 16927 10790108)))))
      (.split 3 5
        (.split 1 4
          (.take 13010 34348)
          (.split 2 4
            (.take 13010 4297260)
            (.split 4 5
              (.outOfOrder 4 5)
              (.outOfOrder 4 5))))
        (.split 4 5
          (.split 1 3
            (.take 13010 2228459)
            (.split 2 3
              (.take 13010 277119211)
              (.outOfOrder 3 4)))
          (.split 1 3
            (.split 1 4
              (.split 1 5
                (.take 15768 4298793)
                (.split 2 5
                  (.take 12857 168668)
                  (.take 23202 10555468)))
              (.split 2 4
                (.split 1 5
                  (.take 12857 2123)
                  (.split 2 5
                    (.outOfOrder 1 2)
                    (.take 4905 6297745)))
                (.split 1 5
                  (.outOfOrder 4 5)
                  (.split 2 5
                    (.outOfOrder 4 5)
                    (.take 126 0)))))
            (.split 2 3
              (.split 1 4
                (.split 1 5
                  (.take 12857 25)
                  (.split 2 5
                    (.outOfOrder 1 2)
                    (.take 4905 98402)))
                (.split 2 4
                  (.outOfOrder 1 2)
                  (.split 1 5
                    (.outOfOrder 4 5)
                    (.outOfOrder 1 2))))
              (.split 1 4
                (.outOfOrder 3 4)
                (.split 2 4
                  (.outOfOrder 3 4)
                  (.split 1 5
                    (.outOfOrder 3 5)
                    (.split 2 5
                      (.outOfOrder 1 2)
                      (.take 30992 411476496))))))))))
    (.split 1 3
      (.split 2 4
        (.split 1 5
          (.take 13010 33816)
          (.split 2 5
            (.take 13010 67587)
            (.split 3 5
              (.take 13010 1553)
              (.split 4 5
                (.take 13010 2051)
                (.take 16927 168596)))))
        (.split 2 5
          (.split 1 4
            (.take 13010 2164268)
            (.split 3 4
              (.take 13010 99436)
              (.split 4 5
                (.outOfOrder 4 5)
                (.outOfOrder 4 5))))
          (.split 4 5
            (.split 2 3
              (.outOfOrder 2 3)
              (.outOfOrder 2 3))
            (.split 2 3
              (.outOfOrder 2 3)
              (.outOfOrder 2 3)))))
      (.split 1 4
        (.split 2 3
          (.split 1 5
            (.take 13010 2164739)
            (.split 2 5
              (.outOfOrder 1 2)
              (.split 3 5
                (.outOfOrder 1 3)
                (.split 4 5
                  (.outOfOrder 1 4)
                  (.take 16927 10791123)))))
          (.split 2 5
            (.split 3 4
              (.take 13010 8458475)
              (.split 3 5
                (.outOfOrder 3 5)
                (.outOfOrder 3 4)))
            (.split 3 5
              (.split 2 4
                (.outOfOrder 2 4)
                (.outOfOrder 2 3))
              (.split 2 4
                (.outOfOrder 2 4)
                (.outOfOrder 2 4)))))
        (.split 1 5
          (.split 2 3
            (.split 2 4
              (.outOfOrder 1 2)
              (.split 3 4
                (.outOfOrder 1 3)
                (.split 4 5
                  (.outOfOrder 1 5)
                  (.outOfOrder 4 5))))
            (.split 2 4
              (.split 3 4
                (.outOfOrder 1 4)
                (.split 3 5
                  (.outOfOrder 1 5)
                  (.outOfOrder 3 4)))
              (.split 3 4
                (.split 2 5
                  (.outOfOrder 1 5)
                  (.outOfOrder 2 3))
                (.split 2 5
                  (.outOfOrder 1 5)
                  (.outOfOrder 2 5)))))
          (.split 2 3
            (.outOfOrder 1 2)
            (.split 2 4
              (.outOfOrder 1 2)
              (.split 2 5
                (.outOfOrder 1 2)
                (.split 3 4
                  (.outOfOrder 1 3)
                  (.split 3 5
                    (.outOfOrder 1 3)
                    (.split 4 5
                      (.outOfOrder 1 4)
                      (.take 26896 138512424))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree6d5_ok :
    check (certs6.map Prod.fst) bad6 5 tree6d5 (starYes 5) (starNo 5 5) = true := by
  decide +kernel

theorem classify6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Classified bad6 G := by
  refine classify_range (by decide : 0 < 5) (certs6.map Prod.fst) bad6
    slots6 roots6 (good_in_table 6 certs6 certs6_ok) (fun _ => True) ?_ G hc trivial
  intro d dlo dhi hp
  change True at hp
  interval_cases d
  · exact ⟨tree6d1, tree6d1_ok⟩
  · exact ⟨tree6d2, tree6d2_ok⟩
  · exact ⟨tree6d3, tree6d3_ok⟩
  · exact ⟨tree6d4, tree6d4_ok⟩
  · exact ⟨tree6d5, tree6d5_ok⟩

def exceptionsUpTo6 (n : Nat) : List Nat :=
  if n = 4 then bad4 else if n = 5 then bad5 else []

theorem classifyUpTo6 (n : Nat) (h2 : 2 ≤ n) (h6 : n ≤ 6) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → Classified (exceptionsUpTo6 n) G := by
  interval_cases n <;> intro G _ hc
  · exact classify2 G hc
  · exact classify3 G hc
  · exact classify4 G hc
  · exact classify5 G hc
  · exact classify6 G hc

end OMA.FDN1.Small


namespace OMA.FDN1.Small

private theorem fromRel_eq_mask (n m : Nat) :
    SimpleGraph.fromRel (fun a b : Fin n => a.val < b.val ∧
        m.testBit (a.val * (2 * n - a.val - 1) / 2 + (b.val - a.val - 1)) = true)
        = maskGraph n m := by
  ext a b
  by_cases he : a = b
  · subst b
    simp [maskGraph, maskAdj]
  by_cases h : a.val < b.val
  · have hb : ¬ b < a := by
      change ¬ b.val < a.val
      omega
    have hf : a < b := h
    have hn : a.val ≠ b.val := by omega
    simp [maskGraph, maskAdj, edgeIdx, he, hf, hb, hn,
      min_eq_left h.le, max_eq_right h.le]
  · have hn : a.val ≠ b.val := fun e => he (Fin.ext e)
    have h' : b.val < a.val := by omega
    have hf : ¬ a < b := h
    have hb : b < a := h'
    simp [maskGraph, maskAdj, edgeIdx, he, hf, hb, hn,
      min_eq_right h'.le, max_eq_left h'.le]

open Classical in
private theorem inline_result {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    {n : Nat} (e : Fin n ≃ W) {bad : List Nat}
    (h : @Classified n bad (G.comap e) (decidableComap G e))
    (member : ∀ m ∈ bad, (n,m) ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ))) :
    (∃ p ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ)),
      Nonempty (SimpleGraph.fromRel (fun a b : Fin p.1 => a.1 < b.1 ∧
        p.2.testBit (a.1 * (2 * p.1 - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) ≃g G)) ∨
    ∃ w : Finset W → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ v, ∑ S, (if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, (if G.degree v = 1 then (4 / 5 : ℝ) else 1) ≤
        ∑ S, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0 := by
  rcases h with good | ⟨m,hm,p,hp⟩
  · right
    let H := G.comap e
    let : DecidableRel H.Adj := decidableComap G e
    let iso : H ≃g G := SimpleGraph.Iso.comap e G
    have ht (a : Fin n) :
        (if G.degree (e a) = 1 then (4/5 : ℝ) else 1) ≤ leafDemand H a := by
      have hd : G.degree (e a) = H.degree a := iso.degree_eq a
      simp [leafDemand, hd]
    have hw := HasFDomColOn.map e.toEmbedding (fun _ _ h => h) good
        (fun v => if G.degree v = 1 then 4/5 else 1) ht
    have hu : Finset.univ.map e.toEmbedding = Finset.univ := by ext; simp
    rw [hu] at hw
    obtain ⟨w, hnon, _, hmass, hload, hdom⟩ := hw
    refine ⟨w, hnon, hmass, fun v => hload v (Finset.mem_univ v), ?_⟩
    intro v
    convert hdom v (Finset.mem_univ v) using 1
    unfold domProb
    apply Finset.sum_congr rfl
    intro S _
    by_cases hd : v ∈ S ∨ ∃ u ∈ S, G.Adj u v <;> simp [Dominates, hd]
  · left
    refine ⟨(n,m),member m hm,⟨⟨p.trans e, ?_⟩⟩⟩
    intro a b
    change G.Adj (e (p a)) (e (p b)) ↔
      (SimpleGraph.fromRel (fun a b : Fin n => a.val < b.val ∧
        m.testBit (a.val * (2 * n - a.val - 1) / 2 + (b.val - a.val - 1)) = true)).Adj a b
    rw [fromRel_eq_mask, ← sameMaskGraph]
    exact (hp a b).symm

end OMA.FDN1.Small

open OMA.FDN1.Small in
theorem OMA.solution : OMA.R_arxiv_2302_11668_R1_H1_R1_H1_R1.H1 := by
  intro W _ _ G hc lo hi
  classical
  let e := (Fintype.equivFin W).symm
  let H := G.comap e
  let : DecidableRel H.Adj := decidableComap G e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  refine inline_result G e (classifyUpTo6 (Fintype.card W) lo hi H (iso.connected_iff.mpr hc)) ?_
  intro m hm
  generalize hn : Fintype.card W = n at hm lo hi ⊢
  interval_cases n <;> simp [exceptionsUpTo6, bad4, bad5] at hm ⊢
  · exact hm
  · exact hm
