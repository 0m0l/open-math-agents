import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1

/-! Cutting the near labeling at its unique gap gives a distinct
relabeling operation in addition to the earlier reflection fold. -/

namespace GracefulGapCut

open SimpleGraph

/-- Cutting the cyclic order at the gap reverses the separation of a
crossing pair and preserves that of a pair on just one side. -/
theorem gap_cut_distance (q h x y : ℕ) (hh : h < q)
    (hx : x ≤ q) (hy : y ≤ q) (hxh : x ≠ h) (hyh : y ≠ h) :
    let g (l : ℕ) := if l < h then l+q-h else l-h-1
    Nat.dist (g x) (g y) = if (x<h ∧ h<y) ∨ (y<h ∧ h<x) then
      q+1-Nat.dist x y else Nat.dist x y := by
  dsimp only
  by_cases xlt : x < h <;> by_cases ylt : y < h <;>
    simp [xlt,ylt,Nat.dist]
  all_goals first | omega | split_ifs <;> omega

/-- A gap cut is graceful when the crossing weights are closed under
reflection d ↦ q+1-d. It can change the weight of individual edges. -/
theorem graceful_of_gap_cut {V : Type} (T : SimpleGraph V) (q h : ℕ) (f : V → ℕ)
    (hh : h < q) (hi : Function.Injective f) (hb : ∀ x, f x ≤ q) (hhole : ∀ x, f x ≠ h)
    (hf : ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d) :
    let cross (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
    (∀ a b, T.Adj a b → cross a b →
      ∃ u v, T.Adj u v ∧ cross u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
      ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d := by
  intro cross hclose
  let g (x : V) := if f x<h then f x+q-h else f x-h-1
  have hgdist (x y : V) : Nat.dist (g x) (g y) = if cross x y then
      q+1-Nat.dist (f x) (f y) else Nat.dist (f x) (f y) :=
    gap_cut_distance q h (f x) (f y) hh (hb x) (hb y) (hhole x) (hhole y)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y he
    apply hi
    have hx := hb x
    have hy := hb y
    have hxh := hhole x
    have hyh := hhole y
    by_cases xlt : f x<h <;> by_cases ylt : f y<h <;>
      simp [g,xlt,ylt] at he <;> omega
  · intro x
    have hx := hb x
    by_cases h : f x<h <;> simp [g,h] <;> omega
  · intro d hd
    obtain ⟨a,b,hab,he⟩ := hf d hd
    by_cases hcross : cross a b
    · obtain ⟨u,v,huv,hc,hw⟩ := hclose a b hab hcross
      refine ⟨u,v,huv,?_⟩
      rw [hgdist,if_pos hc,hw,he]
      have hle := (Finset.mem_Icc.mp hd).2
      omega
    · exact ⟨a,b,hab,by rw [hgdist,if_neg hcross,he]⟩

/-- An injective near labeling of a tree has exactly one gap in [0,q],
and the gap is interior when both endpoints are used. -/
theorem interior_gap {V : Type} [Fintype V] (q : ℕ) (f : V → ℕ)
    (hcard : Fintype.card V=q) (hi : Function.Injective f) (hb : ∀ x, f x ≤ q)
    (hzero : ∃ u, f u=0) (htop : ∃ t, f t=q) :
    ∃ h, 0<h ∧ h<q ∧ (∀ x, f x ≠ h) ∧ (∀ k ≤ q, k≠h → ∃ x, f x=k) := by
  let A := (Finset.univ : Finset V).image f
  let B := Finset.range (q+1)
  have sub : A ⊆ B := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb v))
  have hA : A.card=q := by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,hcard]
  have hD : (B\A).card=1 := by
    rw [Finset.card_sdiff_of_subset sub,hA]
    simp [B]
  obtain ⟨h,he⟩ := Finset.card_eq_one.mp hD
  have hx : h ∈ B\A := by simp [he]
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hx
  have hle : h≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hin)
  have hole : ∀ x, f x≠h := fun x heq => hout (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,heq⟩)
  have h0 : h≠0 := fun heq => by obtain ⟨u,hu⟩ := hzero; exact hole u (hu.trans heq.symm)
  have hq : h≠q := fun heq => by obtain ⟨t,ht⟩ := htop; exact hole t (ht.trans heq.symm)
  refine ⟨h,Nat.pos_of_ne_zero h0,lt_of_le_of_ne hle hq,hole,?_⟩
  intro k hk hne
  have hm : k ∈ A := by
    by_contra hn
    have hdiff : k ∈ B\A := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hn⟩
    exact hne (by simpa [he] using hdiff)
  obtain ⟨x,_,heq⟩ := Finset.mem_image.mp hm
  exact ⟨x,heq⟩

end GracefulGapCut

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1

open SimpleGraph GracefulGapCut


/-- A near labeling has an integral fold midpoint. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
  T.IsTree →
  let q := T.edgeFinset.card + 1
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  (∃ f h, near f ∧ gap f h ∧ (q+h)%2=0) →
  (∀ f, near f → ∀ t, f t=q → ∀ h<q,
    ∃ x, Relation.ReflTransGen (fun a b =>
      (T.Adj a b ∧ 2*f a≠q+h ∧ 2*f b≠q+h) ∨ f a+f b=q+h) t x ∧ f x≤h) →
  (∀ f h, near f → gap f h → ¬ cutOK f h) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d


/-- Every near labeling has a half-integral fold midpoint. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
  T.IsTree →
  let q := T.edgeFinset.card + 1
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  (∃ f, near f) →
  (∀ f h, near f → gap f h → (q+h)%2=1) →
  (∀ f h, near f → gap f h → ¬ cutOK f h) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d


theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1.H2 := by
  classical
  intro evenAxis oddAxis V _ _ T _ hT q near0 existsNear blocked
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  have hnear : ∃ f, near f := by
    obtain ⟨f,hf,ht⟩ := existsNear
    exact ⟨f,hf.1,hf.2.1,hf.2.2.1,ht,hf.2.2.2⟩
  by_cases cut : ∃ f h, near f ∧ gap f h ∧ cutOK f h
  · obtain ⟨f,h,hf,hgap,hc⟩ := cut
    exact graceful_of_gap_cut T q h f hgap.1 hf.1 hf.2.1 hgap.2 hf.2.2.2.2 hc
  have noCut : ∀ f h, near f → gap f h → ¬ cutOK f h :=
    fun f h hf hg hc => cut ⟨f,h,hf,hg,hc⟩
  by_cases even : ∃ f h, near f ∧ gap f h ∧ (q+h)%2=0
  · exact evenAxis T hT even (fun f hf t ht h hh =>
      blocked f ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.2⟩ t ht h hh) noCut
  · exact oddAxis T hT hnear (fun f h hf hg => by
      by_contra he
      exact even ⟨f,h,hf,hg,by omega⟩) noCut

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1
