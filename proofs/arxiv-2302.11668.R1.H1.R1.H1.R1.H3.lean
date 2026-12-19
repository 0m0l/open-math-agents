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

-- ===== Classify7High.lean =====
namespace OMA.FDN1.Small


def bad7High : List Nat := [1312877, 1345633, 1345645, 1353825, 1362529, 1370721]

def certs7High : List (Nat × List (Nat × Nat)) :=
  [(1996, [(10, 1), (18, 1), (37, 1), (69, 1), (120, 1)]),
   (2046, [(9, 1), (22, 1), (34, 1), (65, 1), (124, 1)]),
   (9676, [(18, 1), (42, 1), (56, 1), (69, 2)]),
   (24653, [(12, 1), (20, 1), (58, 1), (65, 1), (99, 1)]),
   (25025, [(2, 1), (4, 1), (29, 1), (98, 1), (121, 1)]),
   (25032, [(6, 1), (7, 1), (48, 1), (73, 1), (120, 1)]),
   (25036, [(5, 2), (56, 1), (82, 1), (106, 1)]),
   (29060, [(6, 1), (12, 1), (49, 1), (88, 1), (99, 1)]),
   (30785, [(4, 1), (5, 1), (58, 1), (89, 1), (98, 1)]),
   (30797, [(6, 1), (12, 1), (58, 1), (65, 1), (113, 1)]),
   (31105, [(12, 1), (21, 1), (25, 1), (98, 2)]),
   (131135, [(1, 1), (9, 1), (62, 1), (80, 1), (102, 1)]),
   (133403, [(9, 1), (24, 1), (38, 1), (65, 1), (118, 1)]),
   (198931, [(10, 2), (49, 1), (69, 1), (116, 1)]),
   (297057, [(9, 1), (18, 1), (43, 1), (84, 1), (100, 1)]),
   (314449, [(11, 1), (18, 1), (44, 1), (81, 1), (100, 1)]),
   (393293, [(9, 1), (35, 1), (42, 1), (84, 2)]),
   (393339, [(1, 1), (30, 1), (41, 1), (84, 1), (98, 1)]),
   (393665, [(2, 1), (24, 1), (45, 1), (85, 1), (98, 1)]),
   (397622, [(7, 1), (35, 1), (44, 1), (80, 1), (88, 1)]),
   (399756, [(7, 1), (40, 2), (82, 1), (85, 1)]),
   (409985, [(6, 1), (24, 1), (45, 1), (81, 1), (98, 1)]),
   (417868, [(5, 1), (43, 1), (44, 1), (80, 1), (82, 1)]),
   (428145, [(9, 1), (19, 1), (44, 1), (84, 1), (98, 1)]),
   (428339, [(9, 1), (17, 1), (42, 1), (84, 1), (102, 1)]),
   (635672, [(18, 1), (25, 1), (36, 1), (79, 1), (96, 1)]),
   (731401, [(10, 1), (20, 1), (41, 1), (86, 1), (97, 1)]),
   (822849, [(10, 1), (18, 1), (25, 1), (100, 1), (101, 1)]),
   (924056, [(20, 1), (40, 2), (71, 1), (83, 1)]),
   (1050907, [(1, 1), (38, 1), (39, 1), (88, 2)]),
   (1057217, [(6, 1), (40, 1), (57, 1), (66, 1), (85, 1)]),
   (1065420, [(5, 1), (37, 1), (42, 1), (82, 1), (88, 1)]),
   (1073229, [(28, 2), (34, 1), (65, 1), (99, 1)]),
   (1073601, [(6, 1), (38, 1), (41, 1), (80, 1), (89, 1)]),
   (1073608, [(5, 1), (35, 1), (38, 1), (88, 2)]),
   (1073612, [(5, 2), (50, 1), (88, 1), (106, 1)]),
   (1077441, [(5, 1), (45, 1), (50, 1), (66, 1), (88, 1)]),
   (1079361, [(4, 1), (5, 1), (50, 1), (73, 1), (122, 1)]),
   (1079372, [(12, 1), (35, 1), (52, 1), (67, 1), (88, 1)]),
   (1106120, [(7, 1), (40, 1), (52, 1), (67, 1), (88, 1)]),
   (1167625, [(15, 1), (38, 1), (48, 1), (73, 1), (80, 1)]),
   (1181723, [(9, 1), (36, 1), (58, 1), (65, 1), (86, 1)]),
   (1181978, [(25, 1), (38, 1), (42, 1), (65, 1), (84, 1)]),
   (1282313, [(15, 1), (24, 1), (48, 1), (66, 1), (101, 1)]),
   (1317260, [(18, 1), (40, 2), (71, 1), (85, 1)]),
   (1346641, [(19, 1), (22, 1), (36, 1), (73, 1), (104, 1)]),
   (1350056, [(25, 1), (41, 1), (48, 1), (70, 2)]),
   (1443922, [(9, 1), (27, 1), (36, 1), (84, 1), (98, 1)]),
   (1448530, [(27, 1), (36, 1), (40, 1), (68, 1), (83, 1)]),
   (1721376, [(20, 1), (43, 1), (63, 1), (64, 2)]),
   (1723425, [(31, 1), (42, 1), (53, 1), (64, 2)]),
   (1754224, [(11, 1), (52, 2), (67, 1), (72, 1)])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem certs7High_ok : tableOk 7 certs7High = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem slots7High : UniqueSlots 7 := by
  unfold UniqueSlots
  decide +kernel

theorem roots7High : RootSlots 6 := by
  unfold RootSlots
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree7d4 : Tree 7 :=
  .split 5 6
    (.split 1 5
      (.split 2 6
        (.split 3 4
          (.take 1167625 411345973)
          (.split 1 3
            (.split 1 4
              (.take 1346641 403118860)
              (.split 2 4
                (.take 314449 403118860)
                (.split 4 5
                  (.take 428145 4659916)
                  (.split 4 6
                    (.take 1346641 268802868)
                    (.take 417868 679748339)))))
            (.split 2 3
              (.split 1 4
                (.take 314449 8396009)
                (.split 2 4
                  (.take 1346641 402959028)
                  (.split 4 5
                    (.take 1346641 34484)
                    (.split 4 6
                      (.take 428145 11220252)
                      (.take 417868 813966569)))))
              (.split 3 5
                (.split 1 4
                  (.take 428145 298234659)
                  (.split 2 4
                    (.take 1346641 2237683)
                    (.split 4 5
                      (.take 1448530 34306)
                      (.split 4 6
                        (.take 428339 211740)
                        (.take 822849 8396009)))))
                (.split 3 6
                  (.split 1 4
                    (.take 1346641 17205345011)
                    (.split 2 4
                      (.take 428145 175316)
                      (.split 4 5
                        (.take 428339 3308)
                        (.split 4 6
                          (.outOfOrder 5 6)
                          (.take 822849 34379316371)))))
                  (.split 1 4
                    (.outOfOrder 3 4)
                    (.split 2 4
                      (.outOfOrder 3 4)
                      (.split 4 5
                        (.outOfOrder 3 4)
                        (.split 4 6
                          (.outOfOrder 3 4)
                          (.take 1181723 103082))))))))))
        (.split 3 6
          (.split 2 4
            (.take 1167625 4330037)
            (.split 1 2
              (.split 1 4
                (.take 1346641 17203403532)
                (.split 3 4
                  (.take 314449 17203403532)
                  (.split 4 5
                    (.take 428145 72436)
                    (.split 4 6
                      (.take 1346641 6298420)
                      (.take 417868 10621107)))))
              (.split 2 3
                (.split 1 4
                  (.take 314449 537242793)
                  (.split 3 4
                    (.outOfOrder 2 3)
                    (.split 4 5
                      (.take 1346641 564)
                      (.split 4 6
                        (.take 428145 175324)
                        (.take 417868 12718249)))))
                (.split 2 5
                  (.split 1 4
                    (.take 428145 6761036)
                    (.split 3 4
                      (.outOfOrder 2 3)
                      (.split 4 5
                        (.take 1448530 528)
                        (.split 4 6
                          (.take 428339 7023380)
                          (.take 822849 537242793)))))
                  (.outOfOrder 2 3)))))
          (.split 4 6
            (.split 2 3
              (.take 1167625 275023925)
              (.split 1 2
                (.split 1 3
                  (.take 1346641 268836073)
                  (.split 3 4
                    (.take 314449 268836073)
                    (.split 3 5
                      (.take 428145 4635939)
                      (.outOfOrder 3 4))))
                (.split 2 4
                  (.split 1 3
                    (.take 314449 25795697290)
                    (.split 3 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 3 4)))
                  (.split 2 5
                    (.split 1 3
                      (.take 428145 422227234)
                      (.split 3 4
                        (.outOfOrder 2 4)
                        (.split 3 5
                          (.take 1448530 33827)
                          (.outOfOrder 3 4))))
                    (.outOfOrder 2 4)))))
            (.split 2 3
              (.split 1 6
                (.split 1 4
                  (.take 731401 10686668)
                  (.split 2 4
                    (.take 1073612 1025)
                    (.split 3 4
                      (.take 1073612 98378)
                      (.split 4 5
                        (.take 731401 146815772)
                        (.take 1282313 67168)))))
                (.split 1 4
                  (.take 1106120 52093827795)
                  (.split 2 4
                    (.take 1065420 65653)
                    (.split 3 4
                      (.take 1065420 6296245)
                      (.split 4 5
                        (.take 397622 12887276)
                        (.take 133403 72412))))))
              (.split 2 4
                (.split 1 6
                  (.split 1 3
                    (.take 731401 683946787)
                    (.split 3 4
                      (.take 1073612 8393363)
                      (.split 3 5
                        (.take 731401 2293996)
                        (.outOfOrder 3 4))))
                  (.split 1 3
                    (.take 1106120 811870996)
                    (.split 3 4
                      (.take 1065420 537175285)
                      (.split 3 5
                        (.take 397622 824785692)
                        (.outOfOrder 3 4)))))
                (.split 3 4
                  (.split 1 6
                    (.split 1 2
                      (.take 731401 43778581282)
                      (.split 2 5
                        (.take 731401 146907308)
                        (.outOfOrder 2 3)))
                    (.split 1 2
                      (.take 1106120 51825130268)
                      (.split 2 5
                        (.take 397622 12888852)
                        (.outOfOrder 2 3))))
                  (.split 1 6
                    (.split 1 2
                      (.split 1 3
                        (.aboveDegree 1)
                        (.split 3 5
                          (.split 1 4
                            (.aboveDegree 1)
                            (.split 4 5
                              (.take 1346641 98420)
                              (.take 417868 813968083)))
                          (.split 1 4
                            (.aboveDegree 1)
                            (.split 4 5
                              (.outOfOrder 3 4)
                              (.take 1073229 17)))))
                      (.split 2 5
                        (.split 1 3
                          (.split 1 4
                            (.aboveDegree 1)
                            (.split 4 5
                              (.take 1346641 4200052)
                              (.take 417868 52093827795)))
                          (.split 3 5
                            (.split 1 4
                              (.take 1346641 268833523)
                              (.split 4 5
                                (.aboveDegree 5)
                                (.take 397622 10621635)))
                            (.split 1 4
                              (.outOfOrder 3 4)
                              (.split 4 5
                                (.outOfOrder 3 4)
                                (.take 1073229 1129)))))
                        (.split 1 3
                          (.outOfOrder 2 3)
                          (.split 3 5
                            (.outOfOrder 2 3)
                            (.split 1 4
                              (.outOfOrder 2 4)
                              (.split 4 5
                                (.outOfOrder 2 4)
                                (.take 1073601 1025)))))))
                    (.split 1 2
                      (.split 1 3
                        (.split 1 4
                          (.aboveDegree 1)
                          (.split 4 5
                            (.take 1065420 2237685)
                            (.take 198931 2261236)))
                        (.split 3 5
                          (.split 1 4
                            (.take 1065420 34485)
                            (.split 4 5
                              (.take 822849 816096452)
                              (.take 1443922 6426801)))
                          (.split 1 4
                            (.outOfOrder 3 4)
                            (.split 4 5
                              (.outOfOrder 3 4)
                              (.take 29060 12593876)))))
                      (.split 2 5
                        (.split 1 3
                          (.split 1 4
                            (.take 1065420 565)
                            (.split 4 5
                              (.take 822849 12751492)
                              (.take 1443922 67697)))
                          (.split 3 5
                            (.split 1 4
                              (.take 822849 816097475)
                              (.split 4 5
                                (.aboveDegree 5)
                                (.take 399756 138513204)))
                            (.split 1 4
                              (.outOfOrder 3 4)
                              (.split 4 5
                                (.outOfOrder 3 4)
                                (.take 31105 816063188)))))
                        (.split 1 3
                          (.outOfOrder 2 3)
                          (.split 3 5
                            (.outOfOrder 2 3)
                            (.split 1 4
                              (.outOfOrder 2 4)
                              (.split 4 5
                                (.outOfOrder 2 4)
                                (.take 1057217 1025))))))))))))))
      (.split 1 6
        (.split 2 5
          (.split 3 4
            (.take 1167625 6427280)
            (.split 1 3
              (.split 1 4
                (.take 1346641 6298228)
                (.split 2 4
                  (.take 314449 6298228)
                  (.split 4 5
                    (.take 1346641 4200052)
                    (.split 4 6
                      (.take 428145 296170268)
                      (.take 417868 52093827795)))))
              (.split 2 3
                (.split 1 4
                  (.take 314449 537312331)
                  (.split 2 4
                    (.outOfOrder 1 2)
                    (.split 4 5
                      (.take 428145 207572)
                      (.split 4 6
                        (.take 1346641 2206516)
                        (.take 417868 43503926347)))))
                (.split 3 5
                  (.split 1 4
                    (.take 1346641 268833523)
                    (.split 2 4
                      (.take 428145 13284643)
                      (.split 4 5
                        (.take 1448530 1049)
                        (.split 4 6
                          (.take 428339 179491)
                          (.take 822849 537177322)))))
                  (.split 3 6
                    (.split 1 4
                      (.take 428145 4627660)
                      (.split 2 4
                        (.take 1346641 143211251)
                        (.split 4 5
                          (.take 428339 2804)
                          (.outOfOrder 5 6))))
                    (.split 1 4
                      (.outOfOrder 3 4)
                      (.split 2 4
                        (.outOfOrder 3 4)
                        (.split 4 5
                          (.outOfOrder 3 4)
                          (.split 4 6
                            (.outOfOrder 3 4)
                            (.take 1181723 6597781))))))))))
          (.split 3 5
            (.split 2 4
              (.take 1167625 67656)
              (.split 1 2
                (.split 1 4
                  (.take 1346641 268802676)
                  (.split 3 4
                    (.take 314449 268802676)
                    (.split 4 5
                      (.take 1346641 98420)
                      (.split 4 6
                        (.outOfOrder 5 6)
                        (.take 417868 813968083)))))
                (.split 2 3
                  (.split 1 4
                    (.take 314449 34383506506)
                    (.split 3 4
                      (.outOfOrder 1 3)
                      (.split 4 5
                        (.take 428145 13285140)
                        (.split 4 6
                          (.outOfOrder 5 6)
                          (.take 417868 679750730)))))
                  (.split 2 6
                    (.split 1 4
                      (.take 428145 430641954)
                      (.split 3 4
                        (.outOfOrder 2 3)
                        (.split 4 5
                          (.take 428339 109236)
                          (.outOfOrder 5 6))))
                    (.outOfOrder 2 3)))))
            (.split 4 5
              (.split 2 3
                (.take 1167625 4297248)
                (.split 1 2
                  (.split 1 3
                    (.take 1346641 17205476427)
                    (.split 3 4
                      (.take 314449 17205476427)
                      (.split 3 6
                        (.outOfOrder 5 6)
                        (.outOfOrder 3 4))))
                  (.split 2 4
                    (.split 1 3
                      (.take 314449 403057266)
                      (.split 3 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 3 4)))
                    (.split 2 6
                      (.outOfOrder 5 6)
                      (.outOfOrder 2 4)))))
              (.outOfOrder 5 6))))
        (.split 1 2
          (.split 3 5
            (.split 4 6
              (.take 1167625 138512437)
              (.split 2 6
                (.split 1 4
                  (.take 314449 6296244)
                  (.split 2 4
                    (.outOfOrder 1 2)
                    (.split 3 4
                      (.take 314449 2206388)
                      (.split 4 5
                        (.take 1346641 6296244)
                        (.take 417868 52093957195)))))
                (.split 3 6
                  (.split 1 4
                    (.take 1073612 538)
                    (.split 2 4
                      (.take 1073612 65625)
                      (.split 3 4
                        (.outOfOrder 1 3)
                        (.split 4 5
                          (.take 731401 415542036)
                          (.take 1282313 33824)))))
                  (.split 1 4
                    (.take 1065420 34485)
                    (.split 2 4
                      (.take 1065420 4200053)
                      (.split 3 4
                        (.take 1106120 12718249)
                        (.split 4 5
                          (.take 397622 12952236)
                          (.take 133403 109204))))))))
            (.split 3 6
              (.split 4 5
                (.take 1167625 2164256)
                (.split 2 5
                  (.split 1 4
                    (.take 314449 402959156)
                    (.split 2 4
                      (.outOfOrder 1 2)
                      (.split 3 4
                        (.take 314449 141241108)
                        (.split 4 6
                          (.outOfOrder 5 6)
                          (.take 417868 679750865)))))
                  (.outOfOrder 5 6)))
              (.split 4 5
                (.split 2 6
                  (.split 1 3
                    (.take 314449 537175283)
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 3 4
                        (.outOfOrder 3 4)
                        (.outOfOrder 3 4))))
                  (.split 4 6
                    (.split 1 3
                      (.take 1073612 34963)
                      (.split 2 3
                        (.take 1073612 4200523)
                        (.outOfOrder 3 4)))
                    (.split 1 3
                      (.take 1065420 2237685)
                      (.split 2 3
                        (.take 1065420 268833525)
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4))))))
                (.split 4 6
                  (.split 2 5
                    (.split 1 3
                      (.take 314449 34379217651)
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4))))
                    (.outOfOrder 5 6))
                  (.split 3 4
                    (.split 2 5
                      (.split 2 6
                        (.take 731401 684040340)
                        (.take 1106120 805911324))
                      (.split 2 6
                        (.outOfOrder 5 6)
                        (.cut 31)))
                    (.split 2 5
                      (.split 2 6
                        (.split 1 3
                          (.split 1 4
                            (.take 1073612 0)
                            (.outOfOrder 1 2))
                          (.outOfOrder 1 2))
                        (.split 1 3
                          (.split 1 4
                            (.take 1065420 53)
                            (.split 2 4
                              (.outOfOrder 1 2)
                              (.take 297057 6597428)))
                          (.split 2 3
                            (.outOfOrder 1 2)
                            (.split 1 4
                              (.outOfOrder 3 4)
                              (.outOfOrder 1 2)))))
                      (.split 2 6
                        (.outOfOrder 5 6)
                        (.cut 31))))))))
          (.split 1 3
            (.split 2 5
              (.split 4 6
                (.take 1167625 2197557)
                (.split 2 6
                  (.split 1 4
                    (.take 1073612 8)
                    (.outOfOrder 1 2))
                  (.split 3 6
                    (.split 1 4
                      (.take 314449 65652)
                      (.outOfOrder 1 3))
                    (.split 1 4
                      (.take 1065420 565)
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 3 4
                          (.outOfOrder 1 3)
                          (.split 4 5
                            (.take 397622 201452)
                            (.take 133403 2780))))))))
              (.split 2 6
                (.split 4 5
                  (.take 1167625 34336)
                  (.split 3 5
                    (.split 1 4
                      (.take 314449 4201268)
                      (.outOfOrder 1 3))
                    (.outOfOrder 5 6)))
                (.split 2 4
                  (.split 3 5
                    (.split 3 6
                      (.outOfOrder 1 3)
                      (.split 4 6
                        (.take 314449 143342234)
                        (.take 1106120 12593940)))
                    (.split 4 5
                      (.split 3 6
                        (.take 314449 2239218)
                        (.split 4 6
                          (.outOfOrder 1 4)
                          (.take 1106120 51825228491)))
                      (.split 3 6
                        (.outOfOrder 5 6)
                        (.split 4 6
                          (.outOfOrder 5 6)
                          (.cut 31)))))
                  (.split 4 5
                    (.split 2 3
                      (.outOfOrder 2 3)
                      (.outOfOrder 2 3))
                    (.split 4 6
                      (.split 2 3
                        (.outOfOrder 2 3)
                        (.outOfOrder 2 3))
                      (.split 2 3
                        (.outOfOrder 2 3)
                        (.outOfOrder 2 3)))))))
            (.split 1 4
              (.split 2 5
                (.split 3 6
                  (.take 1167625 34869)
                  (.split 2 6
                    (.outOfOrder 1 2)
                    (.split 4 6
                      (.outOfOrder 1 4)
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 3 4
                          (.outOfOrder 1 4)
                          (.split 3 5
                            (.take 397622 12892956)
                            (.outOfOrder 3 4)))))))
                (.split 2 6
                  (.split 3 5
                    (.take 1167625 544)
                    (.split 4 5
                      (.outOfOrder 1 4)
                      (.outOfOrder 5 6)))
                  (.split 2 3
                    (.split 3 5
                      (.outOfOrder 1 3)
                      (.split 4 5
                        (.outOfOrder 1 4)
                        (.split 3 6
                          (.outOfOrder 1 3)
                          (.split 4 6
                            (.outOfOrder 1 4)
                            (.cut 31)))))
                    (.split 3 5
                      (.split 2 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 2 3))
                      (.split 3 6
                        (.split 2 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 2 3))
                        (.split 2 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 2 4)))))))
              (.split 2 5
                (.outOfOrder 1 2)
                (.split 2 6
                  (.outOfOrder 1 2)
                  (.split 2 3
                    (.outOfOrder 1 2)
                    (.split 2 4
                      (.outOfOrder 1 2)
                      (.split 3 5
                        (.outOfOrder 1 3)
                        (.split 3 6
                          (.outOfOrder 1 3)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.split 4 5
                              (.outOfOrder 1 4)
                              (.split 4 6
                                (.outOfOrder 1 4)
                                (.cut 31)))))))))))))))
    (.split 1 5
      (.split 2 6
        (.split 3 5
          (.split 4 6
            (.split 1 2
              (.split 1 3
                (.take 314449 6597925)
                (.split 1 4
                  (.split 1 6
                    (.aboveDegree 1)
                    (.split 2 3
                      (.take 428145 407312392)
                      (.split 2 4
                        (.take 1167625 68683)
                        (.split 2 5
                          (.take 428145 34383504497)
                          (.split 3 4
                            (.outOfOrder 2 4)
                            (.split 3 6
                              (.take 428145 6297781)
                              (.outOfOrder 3 4)))))))
                  (.split 1 6
                    (.take 314449 10692803)
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.take 314449 677784648)
                            (.split 3 6
                              (.take 428145 2239706)
                              (.split 4 5
                                (.outOfOrder 3 4)
                                (.exception 1345645 6726964))))))))))
              (.split 1 3
                (.take 1073612 12588685)
                (.split 1 4
                  (.split 1 6
                    (.take 314449 684273948)
                    (.split 2 3
                      (.take 428145 407312392)
                      (.split 2 4
                        (.outOfOrder 1 4)
                        (.split 2 5
                          (.take 428145 34383504497)
                          (.outOfOrder 2 4)))))
                  (.split 1 6
                    (.take 1346641 17203368756)
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.split 3 6
                              (.outOfOrder 1 3)
                              (.split 4 5
                                (.outOfOrder 1 4)
                                (.exception 1312877 173364)))))))))))
            (.split 1 6
              (.split 1 4
                (.take 428145 298105628)
                (.split 2 4
                  (.take 314449 6298700)
                  (.split 3 4
                    (.take 314449 17203368756)
                    (.split 4 5
                      (.take 1346641 6298700)
                      (.take 417868 9127509139)))))
              (.split 3 6
                (.split 1 4
                  (.take 314449 268875572)
                  (.split 2 4
                    (.take 314449 36060)
                    (.split 3 4
                      (.take 428145 2740)
                      (.split 4 5
                        (.take 1346641 36060)
                        (.take 417868 411315369)))))
                (.split 1 4
                  (.take 1181978 12954260)
                  (.split 2 4
                    (.take 1065420 42975409842)
                    (.split 3 4
                      (.take 1181978 824882467)
                      (.split 4 5
                        (.take 1317260 140651010)
                        (.take 9676 671397684))))))))
          (.split 3 6
            (.split 4 5
              (.split 1 2
                (.split 1 3
                  (.split 1 4
                    (.aboveDegree 1)
                    (.split 1 6
                      (.aboveDegree 1)
                      (.split 2 3
                        (.take 1167625 4395740)
                        (.split 2 4
                          (.take 428145 413795376)
                          (.split 2 5
                            (.take 428145 403057265)
                            (.split 3 4
                              (.outOfOrder 2 3)
                              (.split 4 6
                                (.outOfOrder 5 6)
                                (.exception 1370721 51825228491))))))))
                  (.split 1 4
                    (.take 314449 556350685)
                    (.split 1 6
                      (.take 314449 167044)
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 2 5
                            (.outOfOrder 1 2)
                            (.split 3 4
                              (.take 314449 812001866)
                              (.split 4 6
                                (.outOfOrder 3 4)
                                (.exception 1345645 564704499)))))))))
                (.split 1 3
                  (.split 1 4
                    (.take 314449 8694933)
                    (.split 1 6
                      (.take 314449 10691780)
                      (.split 2 3
                        (.outOfOrder 1 3)
                        (.split 2 4
                          (.take 428145 413795376)
                          (.split 2 5
                            (.take 428145 403057265)
                            (.outOfOrder 2 3))))))
                  (.split 1 4
                    (.take 1073612 805709005)
                    (.split 1 6
                      (.take 1346641 268835571)
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 2 5
                            (.outOfOrder 1 2)
                            (.split 3 4
                              (.outOfOrder 1 3)
                              (.split 4 6
                                (.outOfOrder 1 4)
                                (.exception 1312877 11154675))))))))))
              (.split 2 5
                (.split 1 4
                  (.take 314449 25789375796)
                  (.split 2 4
                    (.take 428145 173300)
                    (.split 3 4
                      (.take 314449 2206868)
                      (.split 4 6
                        (.outOfOrder 5 6)
                        (.take 417868 4332777)))))
                (.outOfOrder 5 6)))
            (.split 4 5
              (.split 1 6
                (.split 1 3
                  (.take 428145 4657900)
                  (.split 2 3
                    (.take 314449 131187)
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4))))
                (.split 4 6
                  (.split 1 3
                    (.take 314449 4201203)
                    (.split 2 3
                      (.take 314449 563)
                      (.outOfOrder 3 4)))
                  (.split 1 3
                    (.take 1181978 828941605)
                    (.split 2 3
                      (.take 1065420 671457970)
                      (.split 3 4
                        (.outOfOrder 3 4)
                        (.outOfOrder 3 4))))))
              (.split 4 6
                (.split 2 5
                  (.split 1 3
                    (.take 314449 537176819)
                    (.split 2 3
                      (.take 428145 11091235)
                      (.split 3 4
                        (.outOfOrder 3 4)
                        (.outOfOrder 3 4))))
                  (.outOfOrder 5 6))
                (.split 3 4
                  (.split 1 6
                    (.split 2 5
                      (.take 1073612 2165492)
                      (.outOfOrder 5 6))
                    (.split 2 5
                      (.take 1106120 12593876)
                      (.take 1050907 103082)))
                  (.split 1 6
                    (.split 2 5
                      (.split 1 3
                        (.split 1 4
                          (.aboveDegree 1)
                          (.split 2 4
                            (.take 1346641 165506)
                            (.take 1065420 274894112)))
                        (.split 2 3
                          (.split 1 4
                            (.take 1346641 10556993)
                            (.split 2 4
                              (.aboveDegree 2)
                              (.take 1065420 8864828704)))
                          (.split 1 4
                            (.outOfOrder 3 4)
                            (.split 2 4
                              (.outOfOrder 3 4)
                              (.take 25036 2165492)))))
                      (.outOfOrder 5 6))
                    (.split 2 5
                      (.split 1 3
                        (.split 1 4
                          (.take 1065420 2738)
                          (.split 2 4
                            (.take 417868 101452)
                            (.take 297057 422225204)))
                        (.split 2 3
                          (.split 1 4
                            (.take 417868 8589515)
                            (.outOfOrder 1 2))
                          (.split 1 4
                            (.outOfOrder 3 4)
                            (.split 2 4
                              (.outOfOrder 1 2)
                              (.take 29060 52228076316)))))
                      (.split 1 3
                        (.split 1 4
                          (.take 198931 4562213)
                          (.split 2 4
                            (.take 297057 140519605)
                            (.take 409985 537306225)))
                        (.split 2 3
                          (.split 1 4
                            (.take 297057 67169)
                            (.split 2 4
                              (.outOfOrder 1 2)
                              (.take 409985 131186)))
                          (.split 1 4
                            (.outOfOrder 3 4)
                            (.split 2 4
                              (.outOfOrder 3 4)
                              (.take 393665 6297781))))))))))))
        (.split 3 6
          (.split 2 5
            (.split 4 6
              (.split 1 2
                (.take 1073612 196685)
                (.split 1 3
                  (.split 1 4
                    (.split 1 6
                      (.aboveDegree 1)
                      (.split 2 3
                        (.take 1346641 105036)
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 3))))
                    (.split 1 6
                      (.take 314449 684339411)
                      (.split 2 3
                        (.outOfOrder 1 3)
                        (.split 2 4
                          (.take 1346641 6597268)
                          (.outOfOrder 2 3)))))
                  (.split 1 4
                    (.split 1 6
                      (.take 314449 10690836)
                      (.split 2 3
                        (.take 1346641 105036)
                        (.split 2 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 2 4))))
                    (.split 1 6
                      (.take 1346641 403084084)
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.split 3 5
                              (.outOfOrder 1 3)
                              (.split 4 5
                                (.outOfOrder 1 4)
                                (.exception 1312877 11089716))))))))))
              (.split 1 6
                (.split 1 4
                  (.take 428145 4625140)
                  (.split 2 4
                    (.take 314449 403084084)
                    (.split 3 4
                      (.take 314449 268803148)
                      (.split 4 5
                        (.take 1346641 268803148)
                        (.take 417868 142617834)))))
                (.split 1 4
                  (.take 1181978 203484)
                  (.split 2 4
                    (.take 1181978 12888796)
                    (.split 3 4
                      (.take 1065420 671490803)
                      (.split 4 5
                        (.take 1317260 2164779)
                        (.take 9676 42973308212)))))))
            (.split 4 5
              (.split 1 6
                (.split 1 2
                  (.take 428145 105644)
                  (.split 2 3
                    (.take 314449 8394418)
                    (.split 2 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 2 3))))
                (.split 4 6
                  (.split 1 2
                    (.take 314449 402959026)
                    (.split 2 3
                      (.take 314449 34482)
                      (.outOfOrder 2 4)))
                  (.split 1 2
                    (.take 1181978 12891941)
                    (.split 2 3
                      (.take 1065420 10490611)
                      (.split 2 4
                        (.outOfOrder 2 4)
                        (.outOfOrder 2 3))))))
              (.split 4 6
                (.split 3 5
                  (.split 1 2
                    (.take 314449 34379314866)
                    (.split 2 3
                      (.outOfOrder 2 3)
                      (.outOfOrder 2 3)))
                  (.outOfOrder 5 6))
                (.split 2 4
                  (.split 1 6
                    (.split 3 5
                      (.take 1073612 140520116)
                      (.outOfOrder 5 6))
                    (.split 3 5
                      (.take 1106120 806008596)
                      (.take 1050907 1131)))
                  (.split 1 6
                    (.split 3 5
                      (.split 1 2
                        (.split 1 4
                          (.aboveDegree 1)
                          (.split 3 4
                            (.outOfOrder 2 3)
                            (.take 1065420 6458656)))
                        (.outOfOrder 2 3))
                      (.outOfOrder 5 6))
                    (.split 3 5
                      (.split 1 2
                        (.split 1 4
                          (.take 1065420 173299)
                          (.split 3 4
                            (.outOfOrder 2 3)
                            (.take 297057 4634420)))
                        (.outOfOrder 2 3))
                      (.split 1 2
                        (.split 1 4
                          (.take 198931 105765)
                          (.split 3 4
                            (.take 297057 2164981)
                            (.take 409985 34387605105)))
                        (.split 2 3
                          (.outOfOrder 2 3)
                          (.outOfOrder 2 3)))))))))
          (.split 4 6
            (.split 2 5
              (.split 1 6
                (.split 1 3
                  (.take 428145 296008995)
                  (.split 2 3
                    (.take 314449 8395507)
                    (.split 3 4
                      (.take 314449 4200563)
                      (.split 3 5
                        (.take 1346641 4200563)
                        (.outOfOrder 3 4)))))
                (.split 1 3
                  (.take 1181978 3179)
                  (.split 2 3
                    (.take 1181978 201387)
                    (.split 3 4
                      (.take 1065420 42973308212)
                      (.split 3 5
                        (.take 1317260 138512900)
                        (.outOfOrder 3 4))))))
              (.split 3 5
                (.split 1 6
                  (.split 1 2
                    (.take 428145 6728994)
                    (.split 2 3
                      (.take 314449 537242290)
                      (.split 2 4
                        (.outOfOrder 2 4)
                        (.outOfOrder 2 3))))
                  (.split 1 2
                    (.take 1181978 201437)
                    (.split 2 3
                      (.take 1181978 12888787)
                      (.split 2 4
                        (.outOfOrder 2 4)
                        (.outOfOrder 2 3)))))
                (.split 2 3
                  (.split 1 6
                    (.split 4 5
                      (.take 1073612 9127509139)
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.take 1106120 12593875)
                      (.take 1050907 72412)))
                  (.split 1 6
                    (.split 4 5
                      (.split 1 2
                        (.split 1 3
                          (.aboveDegree 1)
                          (.outOfOrder 3 4))
                        (.outOfOrder 2 4))
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.split 1 2
                        (.split 1 3
                          (.take 1065420 11089716)
                          (.outOfOrder 3 4))
                        (.outOfOrder 2 4))
                      (.split 1 2
                        (.split 1 3
                          (.take 198931 8699101)
                          (.split 3 4
                            (.outOfOrder 3 4)
                            (.outOfOrder 3 4)))
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 4))))))))
            (.split 2 5
              (.split 3 4
                (.split 1 6
                  (.take 1106120 809769676)
                  (.cut 63))
                (.split 1 3
                  (.split 1 4
                    (.split 1 6
                      (.aboveDegree 1)
                      (.cut 63))
                    (.split 2 4
                      (.split 1 6
                        (.take 417868 549757139)
                        (.cut 63))
                      (.split 4 5
                        (.split 1 6
                          (.take 1065420 10491569)
                          (.cut 63))
                        (.split 1 6
                          (.take 1443922 411315277)
                          (.cut 63)))))
                  (.split 2 3
                    (.split 1 4
                      (.split 1 6
                        (.take 417868 6492820)
                        (.cut 63))
                      (.split 2 4
                        (.split 1 6
                          (.take 1065420 72305)
                          (.cut 63))
                        (.split 4 5
                          (.split 1 6
                            (.take 1181978 43780682387)
                            (.cut 63))
                          (.split 1 6
                            (.take 297057 6722356)
                            (.cut 63)))))
                    (.split 3 5
                      (.split 1 4
                        (.split 1 6
                          (.take 1065420 671491313)
                          (.cut 63))
                        (.split 2 4
                          (.split 1 6
                            (.take 1181978 684040332)
                            (.cut 63))
                          (.split 4 5
                            (.split 1 6
                              (.take 1317260 275120233)
                              (.cut 63))
                            (.split 1 6
                              (.take 198931 164084)
                              (.cut 63)))))
                      (.split 1 4
                        (.outOfOrder 3 4)
                        (.split 2 4
                          (.outOfOrder 3 4)
                          (.split 4 5
                            (.outOfOrder 3 4)
                            (.split 1 6
                              (.take 29060 816063188)
                              (.cut 63)))))))))
              (.split 3 5
                (.split 2 4
                  (.split 1 6
                    (.take 1106120 51959730964)
                    (.cut 63))
                  (.split 1 2
                    (.split 1 4
                      (.split 1 6
                        (.aboveDegree 1)
                        (.cut 63))
                      (.split 3 4
                        (.split 1 6
                          (.take 417868 8589955)
                          (.cut 63))
                        (.split 4 5
                          (.split 1 6
                            (.take 1065420 163953)
                            (.cut 63))
                          (.split 1 6
                            (.take 1443922 4332621)
                            (.cut 63)))))
                    (.split 2 3
                      (.outOfOrder 2 3)
                      (.outOfOrder 2 3))))
                (.split 4 5
                  (.split 2 3
                    (.split 1 6
                      (.take 1106120 813968083)
                      (.cut 63))
                    (.split 1 2
                      (.split 1 3
                        (.split 1 6
                          (.aboveDegree 1)
                          (.cut 63))
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))
                      (.split 2 4
                        (.outOfOrder 2 4)
                        (.outOfOrder 2 4))))
                  (.split 2 3
                    (.split 1 4
                      (.split 1 6
                        (.take 1073229 9127509139)
                        (.cut 63))
                      (.split 2 4
                        (.split 1 6
                          (.take 25036 1025)
                          (.cut 63))
                        (.split 3 4
                          (.split 1 6
                            (.take 25036 98378)
                            (.cut 63))
                          (.split 1 6
                            (.take 1077441 164019)
                            (.cut 63)))))
                    (.split 2 4
                      (.split 1 3
                        (.split 1 6
                          (.take 1073229 140520116)
                          (.cut 63))
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))
                      (.split 3 4
                        (.split 1 2
                          (.split 1 6
                            (.take 1073229 2165492)
                            (.cut 63))
                          (.outOfOrder 2 3))
                        (.split 1 2
                          (.split 1 3
                            (.split 1 4
                              (.aboveDegree 1)
                              (.split 1 6
                                (.aboveDegree 1)
                                (.cut 63)))
                            (.split 1 4
                              (.outOfOrder 3 4)
                              (.split 1 6
                                (.take 24653 17)
                                (.cut 63))))
                          (.split 1 3
                            (.outOfOrder 2 3)
                            (.split 1 4
                              (.outOfOrder 2 4)
                              (.split 1 6
                                (.take 25025 1025)
                                (.cut 63))))))))))))))
      (.split 1 6
        (.split 2 5
          (.split 3 5
            (.split 4 6
              (.split 1 2
                (.split 1 3
                  (.split 1 4
                    (.aboveDegree 1)
                    (.split 2 3
                      (.take 1167625 279230260)
                      (.split 2 4
                        (.take 428145 6498320)
                        (.split 2 6
                          (.take 428145 6297777)
                          (.split 3 4
                            (.outOfOrder 2 3)
                            (.split 3 6
                              (.outOfOrder 2 3)
                              (.split 4 5
                                (.take 428145 8394378)
                                (.exception 1370721 675551475))))))))
                  (.split 1 4
                    (.take 314449 8692971)
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 2 6
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.take 314449 43378217616)
                            (.split 3 6
                              (.take 428145 268836057)
                              (.split 4 5
                                (.outOfOrder 3 4)
                                (.exception 1345645 8856275)))))))))
                (.split 1 3
                  (.split 1 4
                    (.take 314449 135850)
                    (.split 2 3
                      (.outOfOrder 1 3)
                      (.split 2 4
                        (.take 428145 6498320)
                        (.split 2 6
                          (.take 428145 6297777)
                          (.outOfOrder 2 3)))))
                  (.split 1 4
                    (.take 1073612 10492051)
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 2 6
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.split 3 6
                              (.outOfOrder 1 3)
                              (.split 4 5
                                (.outOfOrder 1 4)
                                (.exception 1312877 207059))))))))))
              (.split 2 6
                (.split 1 4
                  (.take 314449 402959508)
                  (.split 2 4
                    (.take 428145 13187868)
                    (.split 3 4
                      (.take 314449 141206836)
                      (.split 4 5
                        (.take 1346641 402959508)
                        (.take 417868 277265483)))))
                (.split 3 6
                  (.split 1 4
                    (.take 314449 4201692)
                    (.split 2 4
                      (.take 314449 2275124)
                      (.split 3 4
                        (.take 428145 207636)
                        (.split 4 5
                          (.take 1346641 4201692)
                          (.take 417868 26324151370)))))
                  (.split 1 4
                    (.take 1065420 671491313)
                    (.split 2 4
                      (.take 1181978 829072162)
                      (.split 3 4
                        (.take 1181978 13021987)
                        (.split 4 5
                          (.take 1317260 4298793)
                          (.take 9676 42969151284))))))))
            (.split 4 5
              (.split 3 6
                (.split 1 2
                  (.split 1 3
                    (.take 314449 103084)
                    (.split 1 4
                      (.split 2 3
                        (.take 428145 26065895984)
                        (.split 2 4
                          (.outOfOrder 3 4)
                          (.split 2 6
                            (.outOfOrder 5 6)
                            (.split 3 4
                              (.outOfOrder 2 4)
                              (.outOfOrder 3 4)))))
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 2 6
                            (.outOfOrder 1 2)
                            (.split 3 4
                              (.take 314449 12687529)
                              (.split 4 6
                                (.outOfOrder 3 4)
                                (.exception 1345645 105620))))))))
                  (.split 1 3
                    (.take 1073612 163930)
                    (.split 1 4
                      (.split 2 3
                        (.take 428145 26065895984)
                        (.split 2 4
                          (.outOfOrder 1 4)
                          (.split 2 6
                            (.outOfOrder 5 6)
                            (.outOfOrder 2 4))))
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 2 6
                            (.outOfOrder 1 2)
                            (.split 3 4
                              (.outOfOrder 1 3)
                              (.split 4 6
                                (.outOfOrder 1 4)
                                (.exception 1312877 3220)))))))))
                (.split 2 6
                  (.split 1 3
                    (.take 314449 8393395)
                    (.split 2 3
                      (.take 428145 206060)
                      (.split 3 4
                        (.outOfOrder 3 4)
                        (.outOfOrder 3 4))))
                  (.split 4 6
                    (.split 1 3
                      (.take 314449 65651)
                      (.split 2 3
                        (.take 314449 35571)
                        (.outOfOrder 3 4)))
                    (.split 1 3
                      (.take 1065420 10491569)
                      (.split 2 3
                        (.take 1181978 12952357)
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))))))
              (.split 3 6
                (.outOfOrder 5 6)
                (.split 4 6
                  (.outOfOrder 5 6)
                  (.split 3 4
                    (.split 2 6
                      (.outOfOrder 5 6)
                      (.take 1050907 6597781))
                    (.split 2 6
                      (.outOfOrder 5 6)
                      (.split 1 3
                        (.split 1 4
                          (.take 198931 71276)
                          (.split 2 4
                            (.take 297057 2195618)
                            (.take 409985 8395921)))
                        (.split 2 3
                          (.split 1 4
                            (.take 297057 4298869)
                            (.split 2 4
                              (.outOfOrder 1 2)
                              (.take 409985 8395442)))
                          (.split 1 4
                            (.outOfOrder 3 4)
                            (.split 2 4
                              (.outOfOrder 3 4)
                              (.take 393665 98402)))))))))))
          (.split 3 5
            (.split 4 5
              (.split 2 6
                (.split 1 2
                  (.take 1073612 2561)
                  (.split 1 3
                    (.split 1 4
                      (.split 2 3
                        (.take 1346641 6755109)
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 3)))
                      (.split 2 3
                        (.outOfOrder 1 3)
                        (.split 2 4
                          (.take 1346641 422257957)
                          (.outOfOrder 2 3))))
                    (.split 1 4
                      (.split 2 3
                        (.take 1346641 6755109)
                        (.split 2 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 2 4)))
                      (.split 2 3
                        (.outOfOrder 1 2)
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.split 3 6
                              (.outOfOrder 1 3)
                              (.split 4 6
                                (.outOfOrder 1 4)
                                (.exception 1312877 206044)))))))))
                (.split 3 6
                  (.split 1 2
                    (.take 314449 537177306)
                    (.split 2 3
                      (.outOfOrder 2 3)
                      (.outOfOrder 2 3)))
                  (.split 4 6
                    (.split 1 2
                      (.take 314449 6296242)
                      (.split 2 3
                        (.take 314449 2206386)
                        (.outOfOrder 2 4)))
                    (.split 1 2
                      (.take 1065420 163953)
                      (.split 2 3
                        (.take 1181978 201509)
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 3)))))))
              (.split 2 6
                (.outOfOrder 5 6)
                (.split 4 6
                  (.outOfOrder 5 6)
                  (.split 2 4
                    (.split 3 6
                      (.outOfOrder 5 6)
                      (.take 1050907 72925))
                    (.split 3 6
                      (.outOfOrder 5 6)
                      (.split 1 2
                        (.split 1 4
                          (.take 198931 1644)
                          (.split 3 4
                            (.take 297057 33827)
                            (.take 409985 537339097)))
                        (.split 2 3
                          (.outOfOrder 2 3)
                          (.outOfOrder 2 3))))))))
            (.split 2 6
              (.outOfOrder 5 6)
              (.split 3 6
                (.outOfOrder 5 6)
                (.split 2 3
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 4 5
                      (.take 1050907 4667173)
                      (.cut 95)))
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 2 4
                      (.split 1 3
                        (.split 4 5
                          (.take 297057 8458357)
                          (.cut 95))
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))
                      (.split 3 4
                        (.split 1 2
                          (.split 4 5
                            (.outOfOrder 2 4)
                            (.cut 95))
                          (.outOfOrder 2 3))
                        (.split 4 5
                          (.split 1 2
                            (.split 1 3
                              (.take 198931 135915)
                              (.outOfOrder 3 4))
                            (.outOfOrder 2 4))
                          (.cut 95))))))))))
        (.split 2 5
          (.split 3 6
            (.split 4 5
              (.split 2 6
                (.split 1 2
                  (.take 428145 6759532)
                  (.split 1 3
                    (.take 314449 537242769)
                    (.outOfOrder 1 2)))
                (.split 4 6
                  (.split 1 2
                    (.take 314449 6298225)
                    (.split 1 3
                      (.take 314449 4200049)
                      (.outOfOrder 1 4)))
                  (.split 1 2
                    (.take 1181978 824784677)
                    (.split 1 3
                      (.take 1065420 671393011)
                      (.split 1 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 1 2))))))
              (.split 4 6
                (.split 3 5
                  (.split 1 2
                    (.take 314449 537310833)
                    (.split 1 3
                      (.outOfOrder 1 3)
                      (.outOfOrder 1 3)))
                  (.outOfOrder 5 6))
                (.split 1 4
                  (.split 2 6
                    (.split 3 5
                      (.take 1073612 4299380)
                      (.outOfOrder 5 6))
                    (.split 3 5
                      (.take 1106120 51825260300)
                      (.take 1050907 43)))
                  (.split 2 6
                    (.split 3 5
                      (.split 1 2
                        (.outOfOrder 1 2)
                        (.outOfOrder 1 2))
                      (.outOfOrder 5 6))
                    (.split 3 5
                      (.split 1 2
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 1 3)
                            (.take 297057 177972)))
                        (.outOfOrder 1 3))
                      (.split 1 2
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.take 297057 67829)
                            (.take 409985 537305842)))
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 2))))))))
            (.split 4 6
              (.split 3 5
                (.split 2 6
                  (.split 1 2
                    (.take 428145 430513441)
                    (.split 1 3
                      (.take 314449 34383504497)
                      (.outOfOrder 1 2)))
                  (.split 1 2
                    (.take 1181978 12887261)
                    (.split 1 3
                      (.take 1181978 201365)
                      (.split 1 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 1 2)))))
                (.split 1 3
                  (.split 2 6
                    (.split 4 5
                      (.take 1073612 277265483)
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.take 1106120 809769675)
                      (.take 1050907 2780)))
                  (.split 2 6
                    (.split 4 5
                      (.split 1 2
                        (.outOfOrder 1 2)
                        (.outOfOrder 1 2))
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.split 1 2
                        (.split 2 3
                          (.outOfOrder 1 2)
                          (.outOfOrder 3 4))
                        (.outOfOrder 1 4))
                      (.split 1 2
                        (.split 2 3
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.outOfOrder 3 4)
                            (.outOfOrder 3 4)))
                        (.split 1 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 1 2)))))))
              (.split 3 5
                (.split 1 4
                  (.split 2 6
                    (.take 1106120 811870804)
                    (.cut 63))
                  (.split 1 2
                    (.split 2 4
                      (.outOfOrder 1 2)
                      (.split 3 4
                        (.split 2 6
                          (.outOfOrder 1 2)
                          (.cut 63))
                        (.split 4 5
                          (.split 2 6
                            (.outOfOrder 1 2)
                            (.cut 63))
                          (.split 2 6
                            (.outOfOrder 1 2)
                            (.cut 63)))))
                    (.split 1 3
                      (.outOfOrder 1 3)
                      (.outOfOrder 1 2))))
                (.split 4 5
                  (.split 1 3
                    (.split 2 6
                      (.take 1106120 52093957195)
                      (.cut 63))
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
                      (.split 2 6
                        (.take 25036 8)
                        (.cut 63))
                      (.split 2 4
                        (.split 2 6
                          (.outOfOrder 1 2)
                          (.cut 63))
                        (.split 3 4
                          (.split 2 6
                            (.take 25036 1537)
                            (.cut 63))
                          (.split 2 6
                            (.take 1077441 10555507)
                            (.cut 63)))))
                    (.split 1 4
                      (.split 2 3
                        (.split 2 6
                          (.outOfOrder 1 2)
                          (.cut 63))
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))
                      (.split 3 4
                        (.split 1 2
                          (.outOfOrder 1 2)
                          (.outOfOrder 1 2))
                        (.split 1 2
                          (.outOfOrder 1 2)
                          (.outOfOrder 1 2)))))))))
          (.split 2 6
            (.split 3 5
              (.split 4 5
                (.split 3 6
                  (.split 1 2
                    (.take 314449 8395993)
                    (.split 1 3
                      (.outOfOrder 1 3)
                      (.outOfOrder 1 3)))
                  (.split 4 6
                    (.split 1 2
                      (.take 314449 98417)
                      (.split 1 3
                        (.take 314449 268802673)
                        (.outOfOrder 1 4)))
                    (.split 1 2
                      (.take 1065420 10490546)
                      (.split 1 3
                        (.take 1181978 12887333)
                        (.split 1 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 1 2))))))
                (.split 4 6
                  (.outOfOrder 5 6)
                  (.split 1 4
                    (.split 3 6
                      (.outOfOrder 5 6)
                      (.take 1050907 3293))
                    (.split 3 6
                      (.outOfOrder 5 6)
                      (.split 1 2
                        (.split 2 4
                          (.outOfOrder 1 2)
                          (.split 3 4
                            (.take 297057 1059)
                            (.take 409985 8395915)))
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 2)))))))
              (.split 3 6
                (.outOfOrder 5 6)
                (.split 1 3
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 4 5
                      (.take 1050907 210725)
                      (.cut 95)))
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 1 4
                      (.split 2 3
                        (.split 4 5
                          (.take 297057 131253)
                          (.cut 95))
                        (.split 3 4
                          (.outOfOrder 3 4)
                          (.outOfOrder 3 4)))
                      (.split 3 4
                        (.split 1 2
                          (.outOfOrder 1 2)
                          (.outOfOrder 1 2))
                        (.split 4 5
                          (.split 1 2
                            (.outOfOrder 1 2)
                            (.outOfOrder 1 2))
                          (.cut 95))))))))
            (.split 3 5
              (.split 4 6
                (.split 1 2
                  (.split 3 6
                    (.split 4 5
                      (.take 1073612 26324151370)
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.take 1106120 12685481)
                      (.take 1050907 109204)))
                  (.split 3 6
                    (.split 4 5
                      (.split 1 3
                        (.outOfOrder 1 3)
                        (.outOfOrder 1 3))
                      (.outOfOrder 5 6))
                    (.split 4 5
                      (.split 1 3
                        (.split 2 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 2 3))
                        (.outOfOrder 1 4))
                      (.split 1 3
                        (.split 2 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 2 3))
                        (.split 1 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 1 3))))))
                (.split 4 5
                  (.split 1 2
                    (.split 3 6
                      (.take 1106120 813968089)
                      (.cut 63))
                    (.split 1 3
                      (.split 2 3
                        (.outOfOrder 1 3)
                        (.outOfOrder 2 3))
                      (.split 1 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 1 3))))
                  (.split 1 2
                    (.split 1 4
                      (.split 3 6
                        (.take 25036 538)
                        (.cut 63))
                      (.split 2 4
                        (.split 3 6
                          (.take 25036 65625)
                          (.cut 63))
                        (.split 3 4
                          (.split 3 6
                            (.outOfOrder 1 3)
                            (.cut 63))
                          (.split 3 6
                            (.take 1077441 677653578)
                            (.cut 63)))))
                    (.split 1 4
                      (.split 2 3
                        (.split 3 6
                          (.outOfOrder 1 3)
                          (.cut 63))
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 3)))
                      (.split 2 4
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 2))
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 3)))))))
              (.split 3 6
                (.split 1 2
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 4 5
                      (.take 1050907 7021861)
                      (.cut 95)))
                  (.split 4 6
                    (.outOfOrder 5 6)
                    (.split 1 4
                      (.split 2 3
                        (.split 4 5
                          (.take 297057 8398069)
                          (.cut 95))
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 3)))
                      (.split 2 4
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 2))
                        (.split 4 5
                          (.split 1 3
                            (.outOfOrder 1 3)
                            (.outOfOrder 1 3))
                          (.cut 95))))))
                (.split 1 2
                  (.split 3 4
                    (.split 4 5
                      (.split 4 6
                        (.take 1073229 543435378)
                        (.cut 63))
                      (.cut 95))
                    (.split 4 5
                      (.split 1 3
                        (.split 4 6
                          (.take 25036 34963)
                          (.cut 63))
                        (.split 2 3
                          (.split 4 6
                            (.outOfOrder 3 4)
                            (.cut 63))
                          (.outOfOrder 3 4)))
                      (.cut 95)))
                  (.split 1 3
                    (.split 2 4
                      (.split 4 5
                        (.split 4 6
                          (.outOfOrder 1 4)
                          (.cut 63))
                        (.cut 95))
                      (.split 4 5
                        (.split 2 3
                          (.outOfOrder 2 3)
                          (.outOfOrder 2 3))
                        (.cut 95)))
                    (.split 2 3
                      (.split 1 4
                        (.split 4 5
                          (.outOfOrder 1 4)
                          (.cut 95))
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
                              (.cut 95))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree7d4_ok :
    check (certs7High.map Prod.fst) bad7High 4 tree7d4 (starYes 4) (starNo 6 4) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree7d5 : Tree 7 :=
  .split 1 6
    (.split 2 6
      (.split 3 4
        (.split 1 5
          (.take 1167625 6429185)
          (.split 2 5
            (.take 1167625 411347458)
            (.split 3 5
              (.take 1350056 34858)
              (.split 4 5
                (.take 1350056 2198176)
                (.split 5 6
                  (.take 924056 6488357)
                  (.take 1079372 816063188))))))
        (.split 3 5
          (.split 1 4
            (.take 1167625 100960)
            (.split 2 4
              (.take 1167625 6460064)
              (.split 4 5
                (.take 1350056 140651010)
                (.split 4 6
                  (.take 924056 101380)
                  (.outOfOrder 4 5)))))
          (.split 4 5
            (.split 1 3
              (.take 1167625 2089)
              (.split 2 3
                (.take 1167625 133706)
                (.split 3 6
                  (.take 924056 2099)
                  (.outOfOrder 3 4))))
            (.split 1 3
              (.split 1 4
                (.split 1 5
                  (.take 1448530 6426793)
                  (.split 2 5
                    (.take 1346641 403088500)
                    (.split 5 6
                      (.take 428339 71284)
                      (.take 822849 671560476))))
                (.split 2 4
                  (.split 1 5
                    (.take 1346641 25795566669)
                    (.split 2 5
                      (.take 1346641 34383375509)
                      (.split 5 6
                        (.take 428145 422257957)
                        (.take 417868 52228076316))))
                  (.split 4 6
                    (.split 1 5
                      (.take 428339 4562213)
                      (.split 2 5
                        (.take 428145 6597780)
                        (.split 5 6
                          (.take 1448530 4332145)
                          (.take 822849 671457972))))
                    (.split 1 5
                      (.outOfOrder 4 5)
                      (.split 2 5
                        (.outOfOrder 4 5)
                        (.split 5 6
                          (.outOfOrder 4 5)
                          (.take 1181723 8862297)))))))
              (.split 2 3
                (.split 1 4
                  (.split 1 5
                    (.take 1346641 537242701)
                    (.split 2 5
                      (.take 1346641 403057813)
                      (.split 5 6
                        (.take 428145 6755109)
                        (.take 417868 816063188))))
                  (.split 2 4
                    (.split 1 5
                      (.take 1346641 6298292)
                      (.outOfOrder 1 2))
                    (.split 4 6
                      (.split 1 5
                        (.take 428145 105548)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 5 6
                            (.take 1448530 142617266)
                            (.take 822849 10491572))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 5 6
                            (.outOfOrder 4 5)
                            (.take 1181723 556481178)))))))
                (.split 3 6
                  (.split 1 4
                    (.split 1 5
                      (.take 428339 293911773)
                      (.split 2 5
                        (.take 428145 135859)
                        (.split 5 6
                          (.take 1448530 275126897)
                          (.take 822849 42975411347))))
                    (.split 2 4
                      (.split 1 5
                        (.take 428145 2163)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 5 6
                            (.take 1448530 8993254066)
                            (.take 822849 671491315))))
                      (.split 4 6
                        (.split 1 5
                          (.take 1448530 4299377)
                          (.split 2 5
                            (.take 1448530 140520114)
                            (.split 5 6
                              (.take 2046 824784677)
                              (.take 635672 138512437))))
                        (.split 1 5
                          (.outOfOrder 4 5)
                          (.split 2 5
                            (.outOfOrder 4 5)
                            (.split 5 6
                              (.outOfOrder 4 5)
                              (.take 30797 805910309)))))))
                  (.split 1 4
                    (.outOfOrder 3 4)
                    (.split 2 4
                      (.outOfOrder 3 4)
                      (.split 4 6
                        (.outOfOrder 3 4)
                        (.split 1 5
                          (.outOfOrder 3 5)
                          (.split 2 5
                            (.outOfOrder 3 5)
                            (.split 5 6
                              (.outOfOrder 3 5)
                              (.take 1996 51563242789)))))))))))))
      (.split 3 6
        (.split 2 4
          (.split 1 5
            (.take 1167625 277187073)
            (.split 2 5
              (.take 1350056 2230931)
              (.split 3 5
                (.take 1167625 4330027)
                (.split 4 5
                  (.take 1350056 138578115)
                  (.split 5 6
                    (.take 924056 274923813)
                    (.take 1079372 52228044564))))))
          (.split 2 5
            (.split 1 4
              (.take 1167625 4363808)
              (.split 3 4
                (.take 1167625 279218371)
                (.split 4 5
                  (.take 1350056 2164779)
                  (.split 4 6
                    (.take 924056 4295684)
                    (.outOfOrder 4 5)))))
            (.split 4 5
              (.split 1 2
                (.take 1167625 133745)
                (.split 2 3
                  (.outOfOrder 2 3)
                  (.outOfOrder 2 3)))
              (.split 1 2
                (.split 1 4
                  (.split 1 5
                    (.take 1448530 67689)
                    (.split 3 5
                      (.take 1346641 4201076)
                      (.split 5 6
                        (.take 428339 291967781)
                        (.take 822849 42973471508))))
                  (.split 3 4
                    (.split 1 5
                      (.take 1346641 268835917)
                      (.split 3 5
                        (.outOfOrder 2 3)
                        (.split 5 6
                          (.take 428145 4667173)
                          (.take 417868 816063252))))
                    (.split 4 6
                      (.split 1 5
                        (.take 428339 4561996)
                        (.split 3 5
                          (.take 428145 72924)
                          (.split 5 6
                            (.take 1448530 411314801)
                            (.take 822849 10490612))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 3 5
                          (.outOfOrder 4 5)
                          (.split 5 6
                            (.outOfOrder 4 5)
                            (.take 1181723 135915)))))))
                (.split 2 3
                  (.outOfOrder 2 3)
                  (.outOfOrder 2 3))))))
        (.split 4 6
          (.split 2 3
            (.split 1 5
              (.take 1167625 4298793)
              (.split 2 5
                (.take 1350056 140682244)
                (.split 3 5
                  (.take 1350056 2165252)
                  (.split 4 5
                    (.take 1167625 275024388)
                    (.split 5 6
                      (.take 924056 4328669)
                      (.take 1079372 816063187))))))
            (.split 2 5
              (.split 1 3
                (.take 1167625 279283761)
                (.split 3 4
                  (.take 1167625 4362756)
                  (.split 3 5
                    (.outOfOrder 3 5)
                    (.outOfOrder 3 4))))
              (.split 3 5
                (.split 1 2
                  (.take 1167625 6461489)
                  (.split 2 4
                    (.outOfOrder 2 4)
                    (.outOfOrder 2 3)))
                (.split 1 2
                  (.split 1 3
                    (.split 1 5
                      (.take 1448530 4298857)
                      (.split 4 5
                        (.take 1346641 268867827)
                        (.split 5 6
                          (.take 428339 4594909)
                          (.take 822849 671493322))))
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4)))
                  (.split 2 4
                    (.outOfOrder 2 4)
                    (.outOfOrder 2 4))))))
          (.split 5 6
            (.split 2 3
              (.split 1 4
                (.take 1167625 275122801)
                (.split 2 4
                  (.take 1350056 2197648)
                  (.split 3 4
                    (.take 1350056 33824)
                    (.split 4 5
                      (.outOfOrder 4 5)
                      (.outOfOrder 4 5)))))
              (.split 2 4
                (.split 1 3
                  (.take 1167625 17739972721)
                  (.split 3 4
                    (.take 1350056 2164256)
                    (.split 3 5
                      (.outOfOrder 3 5)
                      (.outOfOrder 3 4))))
                (.split 3 4
                  (.split 1 2
                    (.take 1167625 411467889)
                    (.split 2 5
                      (.outOfOrder 2 5)
                      (.outOfOrder 2 3)))
                  (.split 1 2
                    (.split 1 3
                      (.split 1 4
                        (.take 1448530 67177)
                        (.split 4 5
                          (.outOfOrder 4 5)
                          (.outOfOrder 4 5)))
                      (.split 3 5
                        (.outOfOrder 3 5)
                        (.outOfOrder 3 5)))
                    (.split 2 5
                      (.outOfOrder 2 5)
                      (.outOfOrder 2 5))))))
            (.split 2 3
              (.split 4 5
                (.take 393339 71281)
                (.split 1 4
                  (.split 1 5
                    (.take 397622 12985547)
                    (.split 2 5
                      (.take 1065420 268835441)
                      (.split 3 5
                        (.take 1065420 25795566193)
                        (.take 133403 71755))))
                  (.split 2 4
                    (.split 1 5
                      (.take 1065420 4201073)
                      (.split 2 5
                        (.take 1317260 411476993)
                        (.split 3 5
                          (.take 1181978 12985547)
                          (.take 9676 65653))))
                    (.split 3 4
                      (.split 1 5
                        (.take 1065420 403088497)
                        (.split 2 5
                          (.take 1181978 202890)
                          (.split 3 5
                            (.outOfOrder 2 3)
                            (.take 9676 6296245))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 2 5
                          (.outOfOrder 4 5)
                          (.split 3 5
                            (.outOfOrder 4 5)
                            (.take 1079361 805976787))))))))
              (.split 2 4
                (.split 3 5
                  (.take 393339 4594905)
                  (.split 1 3
                    (.split 1 5
                      (.take 397622 202380)
                      (.split 2 5
                        (.take 1065420 17203337841)
                        (.split 4 5
                          (.take 1065420 537242225)
                          (.take 133403 1113))))
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4))))
                (.split 2 5
                  (.split 3 4
                    (.take 393339 296171297)
                    (.split 1 3
                      (.split 1 4
                        (.take 397622 12952357)
                        (.split 4 5
                          (.outOfOrder 4 5)
                          (.outOfOrder 4 5)))
                      (.split 3 5
                        (.outOfOrder 3 5)
                        (.outOfOrder 3 5))))
                  (.split 3 4
                    (.split 1 2
                      (.split 1 5
                        (.take 397622 3148)
                        (.split 3 5
                          (.outOfOrder 2 3)
                          (.split 4 5
                            (.outOfOrder 2 4)
                            (.take 133403 25))))
                      (.outOfOrder 2 3))
                    (.split 3 5
                      (.split 1 2
                        (.split 1 4
                          (.take 397622 201509)
                          (.split 4 5
                            (.outOfOrder 2 5)
                            (.outOfOrder 4 5)))
                        (.outOfOrder 2 3))
                      (.split 4 5
                        (.split 1 2
                          (.split 1 3
                            (.take 397622 12989149)
                            (.outOfOrder 3 4))
                          (.outOfOrder 2 4))
                        (.split 1 2
                          (.split 1 3
                            (.split 1 4
                              (.split 1 5
                                (.aboveDegree 1)
                                (.take 399756 275120245))
                              (.split 1 5
                                (.outOfOrder 4 5)
                                (.take 31105 805910309)))
                            (.split 1 4
                              (.outOfOrder 3 4)
                              (.split 1 5
                                (.outOfOrder 3 5)
                                (.take 1057217 6297705))))
                          (.split 1 3
                            (.outOfOrder 2 3)
                            (.split 1 4
                              (.outOfOrder 2 4)
                              (.split 1 5
                                (.outOfOrder 2 5)
                                (.take 30785 805910309)))))))))))))))
    (.split 2 6
      (.split 3 6
        (.split 1 4
          (.split 1 5
            (.take 1350056 277250755)
            (.split 2 5
              (.take 1167625 2229930)
              (.split 3 5
                (.take 1167625 34859)
                (.split 4 5
                  (.take 1350056 4360387)
                  (.split 5 6
                    (.take 924056 8864858405)
                    (.take 1079372 816063708))))))
          (.split 1 5
            (.split 2 4
              (.take 1167625 144812162)
              (.split 3 4
                (.take 1167625 2263235)
                (.split 4 5
                  (.take 1350056 67627)
                  (.split 4 6
                    (.take 924056 138513412)
                    (.outOfOrder 4 5)))))
            (.split 4 5
              (.split 1 2
                (.take 1167625 8557234)
                (.split 1 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 1 2)))
              (.split 1 2
                (.split 2 4
                  (.outOfOrder 1 2)
                  (.split 3 4
                    (.split 2 5
                      (.outOfOrder 1 2)
                      (.split 3 5
                        (.outOfOrder 1 3)
                        (.split 5 6
                          (.take 428145 210725)
                          (.take 417868 12750996))))
                    (.split 4 6
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 3 5
                          (.take 428145 3292)
                          (.split 5 6
                            (.take 1448530 26324019890)
                            (.take 822849 671393012))))
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 3 5
                          (.outOfOrder 4 5)
                          (.split 5 6
                            (.outOfOrder 4 5)
                            (.take 1181723 8692971)))))))
                (.split 1 3
                  (.outOfOrder 1 3)
                  (.outOfOrder 1 2))))))
        (.split 4 6
          (.split 1 3
            (.split 1 5
              (.take 1350056 4299268)
              (.split 2 5
                (.take 1167625 140651010)
                (.split 3 5
                  (.take 1350056 68100)
                  (.split 4 5
                    (.take 1167625 2198020)
                    (.split 5 6
                      (.take 924056 138546397)
                      (.take 1079372 12750995))))))
            (.split 1 5
              (.split 2 3
                (.take 1167625 9267978418)
                (.split 3 4
                  (.take 1167625 35332)
                  (.split 3 5
                    (.outOfOrder 3 5)
                    (.outOfOrder 3 4))))
              (.split 3 5
                (.split 1 2
                  (.take 1167625 413444146)
                  (.split 1 4
                    (.outOfOrder 1 4)
                    (.outOfOrder 1 2)))
                (.split 1 2
                  (.split 2 3
                    (.outOfOrder 1 2)
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4)))
                  (.split 1 4
                    (.outOfOrder 1 4)
                    (.outOfOrder 1 2))))))
          (.split 5 6
            (.split 1 3
              (.split 1 4
                (.take 1350056 67168)
                (.split 2 4
                  (.take 1167625 9001664690)
                  (.split 3 4
                    (.take 1350056 1056)
                    (.split 4 5
                      (.outOfOrder 4 5)
                      (.outOfOrder 4 5)))))
              (.split 1 4
                (.split 2 3
                  (.take 1167625 142715570)
                  (.split 3 4
                    (.take 1350056 67104)
                    (.split 3 5
                      (.outOfOrder 3 5)
                      (.outOfOrder 3 4))))
                (.split 3 4
                  (.split 1 2
                    (.take 1167625 26326237362)
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 2)))
                  (.split 1 2
                    (.split 2 3
                      (.outOfOrder 1 2)
                      (.split 3 5
                        (.outOfOrder 3 5)
                        (.outOfOrder 3 5)))
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 2))))))
            (.split 1 3
              (.split 4 5
                (.take 393339 1714)
                (.split 1 4
                  (.split 1 5
                    (.take 1317260 6429320)
                    (.split 2 5
                      (.take 1065420 35506)
                      (.split 3 5
                        (.take 1181978 202891)
                        (.take 9676 565))))
                  (.split 2 4
                    (.split 1 5
                      (.take 1065420 2239154)
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 3 5
                          (.take 1065420 403057330)
                          (.take 133403 2195))))
                    (.split 3 4
                      (.split 1 5
                        (.take 1181978 3170)
                        (.split 2 5
                          (.take 1065420 6298290)
                          (.split 3 5
                            (.outOfOrder 1 3)
                            (.take 9676 98421))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 2 5
                          (.outOfOrder 4 5)
                          (.split 3 5
                            (.outOfOrder 4 5)
                            (.take 1079361 51825228491))))))))
              (.split 1 4
                (.split 3 5
                  (.take 393339 142554)
                  (.split 2 3
                    (.split 1 5
                      (.take 1065420 141175474)
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 4 5
                          (.take 1065420 34383375026)
                          (.take 133403 26))))
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4))))
                (.split 1 5
                  (.split 3 4
                    (.take 393339 11220770)
                    (.split 2 3
                      (.split 2 4
                        (.outOfOrder 1 2)
                        (.split 4 5
                          (.outOfOrder 4 5)
                          (.outOfOrder 4 5)))
                      (.split 3 5
                        (.outOfOrder 3 5)
                        (.outOfOrder 3 5))))
                  (.split 3 4
                    (.split 1 2
                      (.outOfOrder 1 2)
                      (.outOfOrder 1 2))
                    (.split 3 5
                      (.split 1 2
                        (.outOfOrder 1 2)
                        (.outOfOrder 1 2))
                      (.split 4 5
                        (.split 1 2
                          (.outOfOrder 1 2)
                          (.outOfOrder 1 2))
                        (.split 1 2
                          (.outOfOrder 1 2)
                          (.outOfOrder 1 2)))))))))))
      (.split 3 6
        (.split 4 6
          (.split 1 2
            (.split 1 5
              (.take 1350056 407278084)
              (.split 2 5
                (.take 1350056 6464516)
                (.split 3 5
                  (.take 1167625 2164779)
                  (.split 4 5
                    (.take 1167625 138512900)
                    (.split 5 6
                      (.take 924056 9001697429)
                      (.take 1079372 199234))))))
            (.split 1 5
              (.split 2 3
                (.take 1167625 144847091)
                (.split 2 4
                  (.take 1167625 2261300)
                  (.split 2 5
                    (.outOfOrder 2 5)
                    (.outOfOrder 2 3))))
              (.split 2 5
                (.split 1 3
                  (.take 1167625 17869975795)
                  (.split 1 4
                    (.outOfOrder 1 4)
                    (.outOfOrder 1 2)))
                (.split 1 3
                  (.split 2 3
                    (.outOfOrder 1 3)
                    (.outOfOrder 2 3))
                  (.split 1 4
                    (.outOfOrder 1 4)
                    (.outOfOrder 1 3))))))
          (.split 5 6
            (.split 1 2
              (.split 1 4
                (.take 1350056 6363208)
                (.split 2 4
                  (.take 1350056 100496)
                  (.split 3 4
                    (.take 1167625 138545907)
                    (.split 4 5
                      (.outOfOrder 4 5)
                      (.outOfOrder 4 5)))))
              (.split 1 4
                (.split 2 3
                  (.take 1167625 2231027)
                  (.split 2 4
                    (.take 1350056 1568)
                    (.split 2 5
                      (.outOfOrder 2 5)
                      (.outOfOrder 2 3))))
                (.split 2 4
                  (.split 1 3
                    (.take 1167625 277121779)
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 2)))
                  (.split 1 3
                    (.split 2 3
                      (.outOfOrder 1 3)
                      (.outOfOrder 2 3))
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 3))))))
            (.split 1 2
              (.split 4 5
                (.take 393339 51)
                (.split 1 4
                  (.split 1 5
                    (.take 1317260 277250755)
                    (.split 2 5
                      (.take 1181978 12985050)
                      (.split 3 5
                        (.take 1065420 2270451)
                        (.take 9676 34485))))
                  (.split 2 4
                    (.split 1 5
                      (.take 1181978 202899)
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 3 5
                          (.take 1065420 268866291)
                          (.take 9676 4200053))))
                    (.split 3 4
                      (.split 1 5
                        (.take 1065420 143211251)
                        (.split 2 5
                          (.take 1065420 17205345011)
                          (.split 3 5
                            (.outOfOrder 1 3)
                            (.take 133403 34))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 2 5
                          (.outOfOrder 4 5)
                          (.split 3 5
                            (.outOfOrder 4 5)
                            (.take 1079361 811870313))))))))
              (.split 1 4
                (.split 2 5
                  (.take 393339 2227)
                  (.split 2 3
                    (.split 1 5
                      (.take 1065420 2243315)
                      (.split 3 5
                        (.outOfOrder 1 3)
                        (.split 4 5
                          (.take 1065420 537180915)
                          (.take 133403 0))))
                    (.split 2 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 2 3))))
                (.split 1 5
                  (.split 2 4
                    (.take 393339 175316)
                    (.split 2 3
                      (.split 3 4
                        (.outOfOrder 1 3)
                        (.split 4 5
                          (.outOfOrder 4 5)
                          (.outOfOrder 4 5)))
                      (.split 2 5
                        (.outOfOrder 2 5)
                        (.outOfOrder 2 3))))
                  (.split 2 4
                    (.split 1 3
                      (.outOfOrder 1 3)
                      (.outOfOrder 1 2))
                    (.split 2 5
                      (.split 1 3
                        (.outOfOrder 1 3)
                        (.outOfOrder 1 2))
                      (.split 4 5
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 3))
                        (.split 1 3
                          (.outOfOrder 1 3)
                          (.outOfOrder 1 3))))))))))
        (.split 4 6
          (.split 5 6
            (.split 1 2
              (.split 1 3
                (.take 1350056 132185)
                (.split 2 3
                  (.take 1350056 2074)
                  (.split 3 4
                    (.take 1167625 8864825652)
                    (.split 3 5
                      (.outOfOrder 3 5)
                      (.outOfOrder 3 4)))))
              (.split 1 3
                (.split 2 3
                  (.take 1350056 32)
                  (.split 2 4
                    (.take 1167625 140673332)
                    (.split 2 5
                      (.outOfOrder 2 5)
                      (.outOfOrder 2 3))))
                (.split 2 3
                  (.split 1 4
                    (.take 1167625 17601560884)
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 2)))
                  (.split 1 4
                    (.split 2 4
                      (.outOfOrder 1 4)
                      (.outOfOrder 2 4))
                    (.split 1 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 1 4))))))
            (.split 1 2
              (.split 3 5
                (.take 393339 3292)
                (.split 1 3
                  (.split 1 5
                    (.take 1317260 4299268)
                    (.split 2 5
                      (.take 1181978 202378)
                      (.split 4 5
                        (.take 1065420 145307444)
                        (.take 9676 2237685))))
                  (.split 2 3
                    (.split 1 5
                      (.take 1181978 3162)
                      (.split 2 5
                        (.outOfOrder 1 2)
                        (.split 4 5
                          (.take 1065420 17207441204)
                          (.take 9676 268833525))))
                    (.split 3 4
                      (.outOfOrder 3 4)
                      (.outOfOrder 3 4)))))
              (.split 1 3
                (.split 2 5
                  (.take 393339 109716)
                  (.split 2 3
                    (.split 1 5
                      (.take 1181978 49)
                      (.split 3 5
                        (.outOfOrder 1 3)
                        (.split 4 5
                          (.take 1065420 403088692)
                          (.take 9676 6297781))))
                    (.split 2 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 2 3))))
                (.split 1 5
                  (.split 2 3
                    (.take 393339 11220252)
                    (.split 2 4
                      (.split 3 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 3 4))
                      (.split 2 5
                        (.outOfOrder 2 5)
                        (.outOfOrder 2 4))))
                  (.split 2 3
                    (.split 1 4
                      (.outOfOrder 1 4)
                      (.outOfOrder 1 2))
                    (.split 2 5
                      (.split 1 4
                        (.outOfOrder 1 4)
                        (.outOfOrder 1 2))
                      (.split 3 5
                        (.split 1 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 1 3))
                        (.split 1 4
                          (.outOfOrder 1 4)
                          (.outOfOrder 1 4)))))))))
          (.split 1 2
            (.split 3 4
              (.split 5 6
                (.take 393339 210725)
                (.cut 63))
              (.split 3 5
                (.split 1 4
                  (.split 5 6
                    (.take 1065420 34485)
                    (.cut 63))
                  (.split 2 4
                    (.split 5 6
                      (.take 1065420 4200053)
                      (.cut 63))
                    (.split 4 5
                      (.outOfOrder 4 5)
                      (.outOfOrder 4 5))))
                (.split 4 5
                  (.split 1 3
                    (.split 5 6
                      (.take 1065420 2237685)
                      (.cut 63))
                    (.split 2 3
                      (.split 5 6
                        (.outOfOrder 3 5)
                        (.cut 63))
                      (.outOfOrder 3 4)))
                  (.split 5 6
                    (.split 1 3
                      (.split 1 4
                        (.take 1317260 67168)
                        (.split 2 4
                          (.take 1181978 12952236)
                          (.outOfOrder 4 5)))
                      (.split 2 3
                        (.split 1 4
                          (.take 1181978 202412)
                          (.split 2 4
                            (.outOfOrder 1 2)
                            (.outOfOrder 4 5)))
                        (.outOfOrder 3 5)))
                    (.cut 63)))))
            (.split 1 3
              (.split 2 4
                (.split 5 6
                  (.take 393339 7021861)
                  (.cut 63))
                (.split 2 5
                  (.split 1 4
                    (.split 5 6
                      (.take 1065420 565)
                      (.cut 63))
                    (.split 3 4
                      (.split 5 6
                        (.take 1065420 98421)
                        (.cut 63))
                      (.split 4 5
                        (.outOfOrder 4 5)
                        (.outOfOrder 4 5))))
                  (.split 4 5
                    (.split 2 3
                      (.outOfOrder 2 3)
                      (.outOfOrder 2 3))
                    (.split 5 6
                      (.split 2 3
                        (.outOfOrder 2 3)
                        (.outOfOrder 2 3))
                      (.cut 63)))))
              (.split 1 4
                (.split 2 3
                  (.split 5 6
                    (.take 393339 142557)
                    (.cut 63))
                  (.split 2 5
                    (.split 3 4
                      (.split 5 6
                        (.take 1065420 8393461)
                        (.cut 63))
                      (.split 3 5
                        (.outOfOrder 3 5)
                        (.outOfOrder 3 4)))
                    (.split 3 5
                      (.split 2 4
                        (.outOfOrder 2 4)
                        (.outOfOrder 2 3))
                      (.split 5 6
                        (.split 2 4
                          (.outOfOrder 2 4)
                          (.outOfOrder 2 4))
                        (.cut 63)))))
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
                      (.split 3 4
                        (.outOfOrder 1 3)
                        (.split 2 5
                          (.outOfOrder 1 2)
                          (.split 3 5
                            (.outOfOrder 1 3)
                            (.split 4 5
                              (.outOfOrder 1 4)
                              (.split 5 6
                                (.outOfOrder 1 5)
                                (.cut 63)))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree7d5_ok :
    check (certs7High.map Prod.fst) bad7High 5 tree7d5 (starYes 5) (starNo 6 5) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def tree7d6 : Tree 7 :=
  .split 1 2
    (.split 3 4
      (.split 5 6
        (.take 1754224 9001667728)
        (.split 1 5
          (.split 1 6
            (.take 924056 407278084)
            (.split 2 6
              (.take 1167625 411479041)
              (.split 3 6
                (.take 1350056 4332545)
                (.split 4 6
                  (.take 1350056 275187777)
                  (.take 1079372 9395845916)))))
          (.split 2 5
            (.split 1 6
              (.take 1167625 26334658634)
              (.split 2 6
                (.take 924056 6464516)
                (.split 3 6
                  (.take 1350056 34866)
                  (.split 4 6
                    (.take 1350056 2198688)
                    (.take 1079372 281328412)))))
            (.split 3 5
              (.split 1 6
                (.take 1350056 277250161)
                (.split 2 6
                  (.take 1350056 2230962)
                  (.split 3 6
                    (.take 924056 34858)
                    (.split 4 6
                      (.take 1167625 138579140)
                      (.take 1079372 26592553610)))))
              (.split 4 5
                (.split 1 6
                  (.take 1350056 17609920625)
                  (.split 2 6
                    (.take 1350056 140683314)
                    (.split 3 6
                      (.take 1167625 8869064988)
                      (.split 4 6
                        (.take 924056 2198176)
                        (.take 1079372 549726858)))))
                (.split 1 6
                  (.outOfOrder 5 6)
                  (.split 2 6
                    (.outOfOrder 5 6)
                    (.split 3 6
                      (.outOfOrder 5 6)
                      (.split 4 6
                        (.outOfOrder 5 6)
                        (.take 1723425 8864795184))))))))))
      (.split 3 5
        (.split 4 6
          (.take 1754224 140683312)
          (.split 1 4
            (.split 1 6
              (.take 924056 6363208)
              (.split 2 6
                (.take 1167625 26466779281)
                (.split 3 6
                  (.take 1350056 279380257)
                  (.split 5 6
                    (.take 1350056 17612050721)
                    (.take 1079372 146810077)))))
            (.split 2 4
              (.split 1 6
                (.take 1167625 413543426)
                (.split 2 6
                  (.take 924056 100496)
                  (.split 3 6
                    (.take 1350056 2264196)
                    (.split 5 6
                      (.take 1350056 140716548)
                      (.take 1079372 4395741)))))
              (.split 4 5
                (.outOfOrder 4 5)
                (.outOfOrder 4 5)))))
        (.split 3 6
          (.split 4 5
            (.take 1754224 9005828624)
            (.split 1 4
              (.split 1 5
                (.take 924056 407245365)
                (.split 2 5
                  (.take 1167625 415640066)
                  (.split 5 6
                    (.outOfOrder 5 6)
                    (.outOfOrder 5 6))))
              (.split 2 4
                (.split 1 5
                  (.take 1167625 26600964234)
                  (.split 2 5
                    (.take 924056 6431797)
                    (.split 5 6
                      (.outOfOrder 5 6)
                      (.outOfOrder 5 6))))
                (.split 4 6
                  (.outOfOrder 4 6)
                  (.outOfOrder 4 6)))))
          (.split 4 5
            (.split 1 3
              (.split 1 6
                (.take 924056 132185)
                (.split 2 6
                  (.take 1167625 547728529)
                  (.split 4 6
                    (.take 1350056 17880461529)
                    (.split 5 6
                      (.take 1350056 277285569)
                      (.take 1079372 9395844901)))))
              (.split 2 3
                (.split 1 6
                  (.take 1167625 8558258)
                  (.split 2 6
                    (.take 924056 2074)
                    (.split 4 6
                      (.outOfOrder 3 4)
                      (.split 5 6
                        (.outOfOrder 3 5)
                        (.take 1079372 281327397)))))
                (.outOfOrder 3 4)))
            (.split 4 6
              (.split 1 3
                (.split 1 5
                  (.take 924056 8459893)
                  (.split 2 5
                    (.take 1167625 8591018)
                    (.split 5 6
                      (.outOfOrder 5 6)
                      (.outOfOrder 5 6))))
                (.split 2 3
                  (.split 1 5
                    (.take 1167625 549825162)
                    (.split 2 5
                      (.take 924056 132789)
                      (.split 5 6
                        (.outOfOrder 3 6)
                        (.outOfOrder 5 6))))
                  (.outOfOrder 3 4)))
              (.split 5 6
                (.split 1 3
                  (.split 1 4
                    (.take 924056 675647796)
                    (.split 2 4
                      (.take 1167625 684042370)
                      (.outOfOrder 4 5)))
                  (.split 2 3
                    (.split 1 4
                      (.take 1167625 43778711690)
                      (.split 2 4
                        (.take 924056 10592564)
                        (.outOfOrder 4 5)))
                    (.outOfOrder 3 5)))
                (.split 1 3
                  (.split 1 4
                    (.split 1 5
                      (.split 1 6
                        (.take 2046 0)
                        (.split 2 6
                          (.take 1448530 411315369)
                          (.take 635672 4298793)))
                      (.split 2 5
                        (.split 1 6
                          (.take 1448530 26324151370)
                          (.split 2 6
                            (.take 428339 6726732)
                            (.take 822849 805741772)))
                        (.split 1 6
                          (.outOfOrder 5 6)
                          (.split 2 6
                            (.outOfOrder 5 6)
                            (.take 30797 528)))))
                    (.split 2 4
                      (.split 1 5
                        (.split 1 6
                          (.take 1448530 413411506)
                          (.split 2 6
                            (.take 428339 104593)
                            (.take 822849 51565376221)))
                        (.split 2 5
                          (.split 1 6
                            (.take 428339 6694005)
                            (.outOfOrder 1 2))
                          (.split 1 6
                            (.outOfOrder 5 6)
                            (.split 2 6
                              (.outOfOrder 1 2)
                              (.take 1181723 694725922)))))
                      (.split 1 5
                        (.outOfOrder 4 5)
                        (.split 2 5
                          (.outOfOrder 4 5)
                          (.split 1 6
                            (.outOfOrder 4 6)
                            (.split 2 6
                              (.outOfOrder 4 6)
                              (.take 1996 34963)))))))
                  (.split 2 3
                    (.split 1 4
                      (.split 1 5
                        (.split 1 6
                          (.take 1448530 8556722)
                          (.split 2 6
                            (.take 428339 104629)
                            (.take 822849 805675813)))
                        (.split 2 5
                          (.split 1 6
                            (.take 428339 1634)
                            (.outOfOrder 1 2))
                          (.split 1 6
                            (.outOfOrder 5 6)
                            (.split 2 6
                              (.outOfOrder 1 2)
                              (.take 1181723 10857761)))))
                      (.split 2 4
                        (.split 1 5
                          (.split 1 6
                            (.take 428339 105108)
                            (.outOfOrder 1 2))
                          (.outOfOrder 1 2))
                        (.split 1 5
                          (.outOfOrder 4 5)
                          (.split 2 5
                            (.outOfOrder 1 2)
                            (.split 1 6
                              (.outOfOrder 4 6)
                              (.outOfOrder 1 2))))))
                    (.split 1 4
                      (.outOfOrder 3 4)
                      (.split 2 4
                        (.outOfOrder 3 4)
                        (.split 1 5
                          (.outOfOrder 3 5)
                          (.split 2 5
                            (.outOfOrder 3 5)
                            (.split 1 6
                              (.outOfOrder 3 6)
                              (.split 2 6
                                (.outOfOrder 1 2)
                                (.take 131135 6695602)))))))))))))))
    (.split 1 3
      (.split 2 4
        (.split 5 6
          (.take 1754224 138545904)
          (.split 1 5
            (.split 1 6
              (.take 924056 4299268)
              (.split 2 6
                (.take 1350056 411509761)
                (.split 3 6
                  (.take 1167625 17744212057)
                  (.split 4 6
                    (.take 1350056 6364256)
                    (.take 1079372 146811668)))))
            (.split 2 5
              (.split 1 6
                (.take 1350056 26334527601)
                (.split 2 6
                  (.outOfOrder 1 2)
                  (.split 3 6
                    (.take 1350056 2098)
                    (.split 4 6
                      (.take 1167625 9003794722)
                      (.take 1079372 281426635)))))
              (.split 3 5
                (.split 1 6
                  (.take 1167625 277253313)
                  (.split 2 6
                    (.take 1350056 133810)
                    (.split 3 6
                      (.outOfOrder 1 3)
                      (.split 4 6
                        (.take 1350056 138610883)
                        (.take 1079372 26592455444)))))
                (.split 4 5
                  (.split 1 6
                    (.take 1350056 407279665)
                    (.split 2 6
                      (.take 1167625 140684292)
                      (.split 3 6
                        (.take 1350056 8868999411)
                        (.split 4 6
                          (.outOfOrder 1 4)
                          (.take 1079372 35182426827)))))
                  (.split 1 6
                    (.outOfOrder 5 6)
                    (.split 2 6
                      (.outOfOrder 5 6)
                      (.split 3 6
                        (.outOfOrder 5 6)
                        (.split 4 6
                          (.outOfOrder 5 6)
                          (.take 1723425 140642864))))))))))
        (.split 2 5
          (.split 4 6
            (.take 1754224 8869002456)
            (.split 1 4
              (.split 1 6
                (.take 924056 67168)
                (.split 2 6
                  (.take 1350056 26470842657)
                  (.split 3 6
                    (.take 1167625 279317721)
                    (.split 5 6
                      (.take 1350056 407312900)
                      (.take 1079372 2293909)))))
              (.split 3 4
                (.split 1 6
                  (.take 1167625 4364339)
                  (.split 2 6
                    (.take 1350056 10625202)
                    (.split 3 6
                      (.outOfOrder 1 3)
                      (.split 5 6
                        (.take 1350056 8871129379)
                        (.take 1079372 415507093)))))
                (.split 4 5
                  (.outOfOrder 4 5)
                  (.outOfOrder 4 5)))))
          (.split 2 6
            (.split 4 5
              (.take 1754224 138610923)
              (.split 1 4
                (.split 1 5
                  (.take 924056 4298805)
                  (.split 3 5
                    (.take 1167625 4397099)
                    (.split 5 6
                      (.outOfOrder 5 6)
                      (.outOfOrder 5 6))))
                (.split 3 4
                  (.split 1 5
                    (.take 1167625 281414347)
                    (.split 3 5
                      (.outOfOrder 1 3)
                      (.split 5 6
                        (.outOfOrder 5 6)
                        (.outOfOrder 5 6))))
                  (.split 4 6
                    (.outOfOrder 4 6)
                    (.outOfOrder 4 6)))))
            (.split 4 5
              (.split 2 3
                (.outOfOrder 2 3)
                (.outOfOrder 2 3))
              (.split 4 6
                (.split 2 3
                  (.outOfOrder 2 3)
                  (.outOfOrder 2 3))
                (.split 5 6
                  (.split 2 3
                    (.outOfOrder 2 3)
                    (.outOfOrder 2 3))
                  (.split 2 3
                    (.outOfOrder 2 3)
                    (.outOfOrder 2 3))))))))
      (.split 1 4
        (.split 2 3
          (.split 5 6
            (.take 1754224 8864828704)
            (.split 1 5
              (.split 1 6
                (.take 924056 277250755)
                (.split 2 6
                  (.take 1350056 8494225)
                  (.split 3 6
                    (.take 1350056 132209)
                    (.split 4 6
                      (.take 1167625 275156036)
                      (.take 1079372 9395911379)))))
              (.split 2 5
                (.split 1 6
                  (.take 1350056 543597681)
                  (.outOfOrder 1 2))
                (.split 3 5
                  (.split 1 6
                    (.take 1350056 8460913)
                    (.outOfOrder 1 3))
                  (.split 4 5
                    (.split 1 6
                      (.take 1167625 17609986316)
                      (.outOfOrder 1 4))
                    (.split 1 6
                      (.outOfOrder 5 6)
                      (.split 2 6
                        (.outOfOrder 1 2)
                        (.split 3 6
                          (.outOfOrder 1 3)
                          (.split 4 6
                            (.outOfOrder 1 4)
                            (.take 1723425 2230832))))))))))
          (.split 2 5
            (.split 3 6
              (.take 1754224 138579232)
              (.split 3 4
                (.split 1 6
                  (.take 1167625 279284740)
                  (.split 2 6
                    (.take 1350056 678043826)
                    (.split 4 6
                      (.outOfOrder 1 4)
                      (.split 5 6
                        (.take 1350056 138611396)
                        (.take 1079372 35182392981)))))
                (.split 3 5
                  (.outOfOrder 3 5)
                  (.outOfOrder 3 4))))
            (.split 2 6
              (.split 3 5
                (.take 1754224 2165804)
                (.split 3 4
                  (.split 1 5
                    (.take 1167625 18008408332)
                    (.split 4 5
                      (.outOfOrder 1 4)
                      (.split 5 6
                        (.outOfOrder 5 6)
                        (.outOfOrder 5 6))))
                  (.split 3 6
                    (.outOfOrder 3 6)
                    (.outOfOrder 3 4))))
              (.split 3 5
                (.split 2 4
                  (.outOfOrder 2 4)
                  (.outOfOrder 2 3))
                (.split 3 6
                  (.split 2 4
                    (.outOfOrder 2 4)
                    (.outOfOrder 2 3))
                  (.split 5 6
                    (.split 2 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 2 4))
                    (.split 2 4
                      (.outOfOrder 2 4)
                      (.outOfOrder 2 4))))))))
        (.split 1 5
          (.split 2 3
            (.split 4 6
              (.take 1754224 138512432)
              (.split 2 4
                (.split 1 6
                  (.take 1350056 43378086001)
                  (.outOfOrder 1 2))
                (.split 3 4
                  (.split 1 6
                    (.take 1350056 675680369)
                    (.outOfOrder 1 3))
                  (.split 4 5
                    (.outOfOrder 4 5)
                    (.outOfOrder 4 5)))))
            (.split 2 4
              (.split 3 6
                (.take 1754224 2164784)
                (.split 3 4
                  (.split 1 6
                    (.take 1350056 43241574513)
                    (.outOfOrder 1 4))
                  (.split 3 5
                    (.outOfOrder 3 5)
                    (.outOfOrder 3 4))))
              (.split 3 4
                (.split 2 6
                  (.take 1754224 33840)
                  (.split 2 5
                    (.outOfOrder 2 5)
                    (.outOfOrder 2 3)))
                (.split 2 6
                  (.split 3 5
                    (.split 4 5
                      (.outOfOrder 1 5)
                      (.outOfOrder 4 5))
                    (.split 3 6
                      (.outOfOrder 3 6)
                      (.outOfOrder 3 5)))
                  (.split 3 6
                    (.split 2 5
                      (.outOfOrder 2 5)
                      (.outOfOrder 2 3))
                    (.split 4 6
                      (.split 2 5
                        (.outOfOrder 2 5)
                        (.outOfOrder 2 4))
                      (.split 2 5
                        (.outOfOrder 2 5)
                        (.outOfOrder 2 5))))))))
          (.split 1 6
            (.split 2 3
              (.split 4 5
                (.take 1754224 8864795184)
                (.split 2 4
                  (.outOfOrder 1 2)
                  (.split 3 4
                    (.outOfOrder 1 3)
                    (.split 4 6
                      (.outOfOrder 1 6)
                      (.outOfOrder 4 6)))))
              (.split 2 4
                (.split 3 5
                  (.take 1754224 138545712)
                  (.split 3 4
                    (.outOfOrder 1 4)
                    (.split 3 6
                      (.outOfOrder 1 6)
                      (.outOfOrder 3 4))))
                (.split 2 5
                  (.split 3 4
                    (.take 1754224 2165296)
                    (.split 3 5
                      (.outOfOrder 1 5)
                      (.split 3 6
                        (.outOfOrder 1 6)
                        (.outOfOrder 3 5))))
                  (.split 3 4
                    (.split 2 6
                      (.outOfOrder 1 6)
                      (.outOfOrder 2 3))
                    (.split 3 5
                      (.split 2 6
                        (.outOfOrder 1 6)
                        (.outOfOrder 2 3))
                      (.split 4 5
                        (.split 2 6
                          (.outOfOrder 1 6)
                          (.outOfOrder 2 4))
                        (.split 2 6
                          (.outOfOrder 1 6)
                          (.outOfOrder 2 6))))))))
            (.split 2 3
              (.outOfOrder 1 2)
              (.split 2 4
                (.outOfOrder 1 2)
                (.split 2 5
                  (.outOfOrder 1 2)
                  (.split 2 6
                    (.outOfOrder 1 2)
                    (.split 3 4
                      (.outOfOrder 1 3)
                      (.split 3 5
                        (.outOfOrder 1 3)
                        (.split 3 6
                          (.outOfOrder 1 3)
                          (.split 4 5
                            (.outOfOrder 1 4)
                            (.split 4 6
                              (.outOfOrder 1 4)
                              (.split 5 6
                                (.outOfOrder 1 5)
                                (.take 1721376 8864795184)))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem tree7d6_ok :
    check (certs7High.map Prod.fst) bad7High 6 tree7d6 (starYes 6) (starNo 6 6) = true := by
  decide +kernel

theorem classify7High (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hc : G.Connected) (hrange : 4 ≤ G.maxDegree) :
    Classified bad7High G := by
  refine classify_range (by decide : 0 < 6) (certs7High.map Prod.fst) bad7High
    slots7High roots7High (good_in_table 7 certs7High certs7High_ok) (fun d => 4 ≤ d) ?_ G hc hrange
  intro d dlo dhi hp
  change 4 ≤ d at hp
  interval_cases d
  · exact ⟨tree7d4, tree7d4_ok⟩
  · exact ⟨tree7d5, tree7d5_ok⟩
  · exact ⟨tree7d6, tree7d6_ok⟩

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
theorem OMA.solution : OMA.R_arxiv_2302_11668_R1_H1_R1_H1_R1.H3 := by
  intro W _ _ G hc hcard hdeg
  classical
  let e := (finCongr hcard.symm).trans (Fintype.equivFin W).symm
  let H := G.comap e
  let : DecidableRel H.Adj := decidableComap G e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  have hd : 4 ≤ H.maxDegree := by rwa [← iso.maxDegree_eq] at hdeg
  refine inline_result G e (classify7High H (iso.connected_iff.mpr hc) hd) ?_
  intro m hm
  simp [bad7High, or_assoc, or_left_comm, or_comm] at hm ⊢
  exact hm
