import OMAStatements.S_mo_358849

-- Problem: Minimum number of swaps needed to 'group' a sequence?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_358849.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO358849

open Equiv OMA.S_mo_358849

/-- The product of the swaps in a list. -/
def sprod {α : Type*} [DecidableEq α] (l : List (α × α)) : Perm α :=
  (l.map fun p => swap p.1 p.2).prod

theorem sprod_nil {α : Type*} [DecidableEq α] : sprod ([] : List (α × α)) = 1 := by
  simp [sprod]

theorem sprod_cons {α : Type*} [DecidableEq α] (a b : α) (l : List (α × α)) :
    sprod ((a, b) :: l) = swap a b * sprod l := by
  simp [sprod]

theorem exec_eq {I C : Type*} [DecidableEq I] (s : I → C) (p : List (I × I)) :
    Exec s p = s ∘ sprod p := by
  induction p generalizing s with
  | nil =>
    funext i
    simp [Exec, sprod_nil]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    show Exec (s ∘ swap a b) xs = _
    rw [ih, sprod_cons]
    funext i
    simp [Function.comp, Perm.mul_apply]

/-! ### Part 1 -/

theorem search_iff {n m : ℕ} (k : ℕ) : ∀ (w : Fin n → Fin m),
    search w k = true ↔ ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p) := by
  induction k with
  | zero =>
    intro w
    constructor
    · intro h
      rw [search] at h
      exact ⟨[], le_rfl, of_decide_eq_true h⟩
    · rintro ⟨p, hp, hg⟩
      have : p = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hp)
      subst this
      rw [search]
      exact decide_eq_true hg
  | succ k ih =>
    intro w
    constructor
    · intro h
      rw [search] at h
      rcases of_decide_eq_true h with h' | ⟨a, b, hab⟩
      · exact ⟨[], by simp, h'⟩
      · obtain ⟨p, hp, hg⟩ := (ih _).mp hab
        exact ⟨(a, b) :: p, by simpa using hp, hg⟩
    · rintro ⟨p, hp, hg⟩
      have h' : Grouped w ∨ ∃ a b : Fin n, search (w ∘ Equiv.swap a b) k = true := by
        cases p with
        | nil => exact Or.inl hg
        | cons x xs =>
          obtain ⟨a, b⟩ := x
          exact Or.inr ⟨a, b, (ih _).mpr ⟨xs, by simpa using hp, hg⟩⟩
      rw [search]
      exact decide_eq_true h'

theorem perm_swaps {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ (N : ℕ) (σ : Perm α), σ.support.card ≤ N →
      ∃ l : List (α × α), l.length ≤ N ∧ sprod l = σ := by
  intro N
  induction N with
  | zero =>
    intro σ h
    have h1 : σ = 1 := by simpa using h
    exact ⟨[], le_rfl, by rw [sprod_nil, h1]⟩
  | succ N ih =>
    intro σ h
    by_cases h1 : σ = 1
    · exact ⟨[], by simp, by rw [sprod_nil, h1]⟩
    · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra hc
        push Not at hc
        exact h1 (Equiv.ext hc)
      have hlt := Equiv.Perm.card_support_swap_mul hx
      obtain ⟨l, hl, hprod⟩ := ih (swap x (σ x) * σ) (by omega)
      refine ⟨(x, σ x) :: l, by simpa using hl, ?_⟩
      rw [sprod_cons, hprod, swap_mul_self_mul]

theorem part1 {n m : ℕ} (w : Fin n → Fin m) :
    IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)}
      (minimum w) := by
  have hn : ∃ p : List (Fin n × Fin n), p.length ≤ n ∧ Grouped (Exec w p) := by
    obtain ⟨l, hl, hprod⟩ := perm_swaps n (Tuple.sort w)
      (by simpa using Finset.card_le_univ (Tuple.sort w).support)
    refine ⟨l, hl, ?_⟩
    rw [exec_eq, hprod]
    intro i j k hij hjk h
    have hm := Tuple.monotone_sort w
    exact le_antisymm ((hm hjk).trans h.ge) (hm hij)
  have hmem : minimum w ∈
      insert n ((Finset.range n).filter fun k => search w k = true) :=
    Finset.min'_mem _ _
  constructor
  · show ∃ p : List (Fin n × Fin n), p.length ≤ minimum w ∧ Grouped (Exec w p)
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      exact hn
    · exact (search_iff _ w).mp (Finset.mem_filter.mp h).2
  · intro k hk
    by_cases hlt : k < n
    · exact Finset.min'_le _ k (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (search_iff k w).mpr hk⟩))
    · exact (Finset.min'_le _ n (Finset.mem_insert_self _ _)).trans (not_lt.mp hlt)

/-! ### Swap factorisations -/

theorem three {α : Type*} [DecidableEq α] (a x y c : α) (hca : c ≠ a)
    (hb : swap x y c ≠ a) :
    ∃ u v, swap a (swap x y c) * swap x y * swap a c = swap u v := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨a, a, by rw [swap_self, swap_self]; ext z; simp [Perm.mul_apply]⟩
  by_cases hcx : c = x
  · subst hcx
    rw [swap_apply_left] at hb ⊢
    refine ⟨c, y, ?_⟩
    ext z
    simp only [Perm.mul_apply, swap_apply_def]
    grind
  by_cases hcy : c = y
  · subst hcy
    rw [swap_apply_right] at hb ⊢
    refine ⟨x, c, ?_⟩
    ext z
    simp only [Perm.mul_apply, swap_apply_def]
    grind
  · rw [swap_apply_of_ne_of_ne hcx hcy]
    exact ⟨swap a c x, swap a c y, by rw [swap_apply_apply, swap_inv]⟩

/-- If a product of swaps moves `a`, splitting `a` off saves one swap. -/
theorem lemX {α : Type*} [DecidableEq α] : ∀ (l : List (α × α)) (a : α), sprod l a ≠ a →
    ∃ l' : List (α × α), l'.length + 1 ≤ l.length ∧
      sprod l' = swap a (sprod l a) * sprod l := by
  intro l
  induction l with
  | nil =>
    intro a h
    simp [sprod_nil] at h
  | cons p l₁ ih =>
    obtain ⟨x, y⟩ := p
    intro a h
    rw [sprod_cons] at h ⊢
    rw [Perm.mul_apply] at h ⊢
    by_cases hc : sprod l₁ a = a
    · rw [hc] at h ⊢
      refine ⟨l₁, by simp, ?_⟩
      have hxy : a = x ∨ a = y := by
        by_contra hn
        push Not at hn
        exact h (swap_apply_of_ne_of_ne hn.1 hn.2)
      rcases hxy with rfl | rfl
      · rw [swap_apply_left, swap_mul_self_mul]
      · rw [swap_apply_right, swap_comm, swap_mul_self_mul]
    · obtain ⟨l₂, hl₂, hp₂⟩ := ih a hc
      obtain ⟨u, v, huv⟩ := three a x y (sprod l₁ a) hc h
      refine ⟨(u, v) :: l₂, by simp only [List.length_cons]; omega, ?_⟩
      rw [sprod_cons, hp₂, ← huv]
      simp [mul_assoc]

theorem comp_swap_eq {β C : Type*} [DecidableEq β] (X : β → C) (a b : β) (h : X a = X b)
    (w : β) : X (swap a b w) = X w := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact h.symm
  · subst h2
    exact h
  · rfl

/-- Contraction: swaps on `β` taking `X` to `R`, where `X` and `R` differ only on the
image of `f`, give at most as many swaps on `α`. -/
theorem contract {α β C : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (R : β → C) :
    ∀ (k : ℕ) (l : List (β × β)) (X : β → C), l.length ≤ k → X ∘ sprod l = R →
      (∀ b, X b ≠ R b → b ∈ Set.range f) →
      ∃ l' : List (α × α), l'.length ≤ k ∧ (X ∘ f) ∘ sprod l' = R ∘ f := by
  intro k
  induction k with
  | zero =>
    intro l X hl hX _
    have : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst this
    refine ⟨[], le_rfl, ?_⟩
    have hXR : X = R := by
      rw [← hX, sprod_nil]
      rfl
    rw [sprod_nil, hXR]
    rfl
  | succ k ih =>
    intro l X hl hX hr
    have hXτ : ∀ z, X (sprod l z) = R z := fun z => congrFun hX z
    by_cases h1 : ∃ a, sprod l a ≠ a ∧ X a = R a
    · obtain ⟨a, ha, hXa⟩ := h1
      obtain ⟨l₂, hl₂, hp₂⟩ := lemX l a ha
      have hXb : X a = X (sprod l a) := by rw [hXτ, hXa]
      obtain ⟨l', hl', h'⟩ := ih l₂ X (by omega) (by
        rw [hp₂]
        funext z
        simp only [Function.comp_apply, Perm.mul_apply]
        rw [comp_swap_eq X _ _ hXb, hXτ]) hr
      exact ⟨l', by omega, h'⟩
    · push Not at h1
      by_cases h2 : sprod l = 1
      · refine ⟨[], by simp, ?_⟩
        have hXR : X = R := by
          rw [← hX, h2]
          rfl
        rw [sprod_nil, hXR]
        rfl
      · obtain ⟨a, ha⟩ : ∃ a, sprod l a ≠ a := by
          by_contra hc
          push Not at hc
          exact h2 (Equiv.ext hc)
        have hb : sprod l (sprod l a) ≠ sprod l a := fun e => ha ((sprod l).injective e)
        obtain ⟨i, hi⟩ := hr a (h1 a ha)
        obtain ⟨j, hj⟩ := hr _ (h1 _ hb)
        obtain ⟨l₂, hl₂, hp₂⟩ := lemX l a ha
        obtain ⟨l', hl', h'⟩ := ih l₂ (X ∘ swap a (sprod l a)) (by omega) (by
          rw [hp₂]
          funext z
          simp only [Function.comp_apply, Perm.mul_apply, swap_apply_self]
          exact hXτ z) (by
          intro c hc
          by_cases hca : c = a
          · exact ⟨i, by rw [hi, hca]⟩
          by_cases hcb : c = sprod l a
          · exact ⟨j, by rw [hj, hcb]⟩
          · apply hr
            simpa only [Function.comp_apply, swap_apply_of_ne_of_ne hca hcb] using hc)
        refine ⟨(i, j) :: l', by simpa using hl', ?_⟩
        rw [sprod_cons]
        funext z
        have := congrFun h' z
        simp only [Function.comp_apply, Perm.mul_apply] at this ⊢
        rw [← hf.swap_apply, hi, hj]
        exact this

theorem sprod_fix {α : Type*} [DecidableEq α] (l : List (α × α)) (z : α)
    (hz : ∀ p ∈ l, z ≠ p.1 ∧ z ≠ p.2) : sprod l z = z := by
  induction l with
  | nil => simp [sprod_nil]
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    rw [sprod_cons, Perm.mul_apply, ih (fun p hp => hz p (List.mem_cons_of_mem _ hp))]
    exact swap_apply_of_ne_of_ne (hz (x, y) List.mem_cons_self).1
      (hz (x, y) List.mem_cons_self).2

theorem exists_untouched {β ι : Type*} [DecidableEq β] [Fintype ι] (l : List (β × β))
    (e : ι → β) (he : Function.Injective e) (h : 2 * l.length < Fintype.card ι) :
    ∃ j, ∀ p ∈ l, e j ≠ p.1 ∧ e j ≠ p.2 := by
  by_contra hc
  push Not at hc
  have hsub : ∀ j ∈ (Finset.univ : Finset ι),
      e j ∈ (l.map Prod.fst ++ l.map Prod.snd).toFinset := by
    intro j _
    obtain ⟨p, hp, hpe⟩ := hc j
    rw [List.mem_toFinset, List.mem_append]
    by_cases h1 : e j = p.1
    · exact Or.inl (List.mem_map.mpr ⟨p, hp, h1.symm⟩)
    · exact Or.inr (List.mem_map.mpr ⟨p, hp, (hpe h1).symm⟩)
  have h1 := Finset.card_le_card_of_injOn e hsub he.injOn
  have h2 := List.toFinset_card_le (l.map Prod.fst ++ l.map Prod.snd)
  rw [Finset.card_univ] at h1
  rw [List.length_append, List.length_map, List.length_map] at h2
  omega

/-! ### Grouped blocks are the rows -/

theorem rows_before {β C : Type*} [Fintype β] [DecidableEq β] [LinearOrder C]
    [WellFoundedLT C]
    (L : β → β → Prop) (row W : β → C) (g : C → β)
    (h1 : ∀ x y z, L x y → L y z → W x = W z → W y = W x)
    (hg1 : ∀ c, row (g c) = c) (hg2 : ∀ c, W (g c) = c)
    (h3 : ∀ x y, row x < row y → L x y)
    (h4 : ∀ x y, L x y ∨ L y x)
    (ψ : β → β) (hψ : Function.Injective ψ) (h5 : ∀ x, W x = row (ψ x)) :
    ∀ c y, row y = c → L y (g c) → W y = c := by
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro y hy hL
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hall : ∀ z, row z = W y → W z = W y := by
        intro z hz
        rcases h4 z (g (W y)) with hz1 | hz1
        · exact ih (W y) hlt z hz hz1
        · have := h1 (g (W y)) z y hz1 (h3 z y (by rw [hz, hy]; exact hlt)) (by rw [hg2])
          rw [this, hg2]
      classical
      let A : Finset β := Finset.univ.filter (fun x => row x = W y)
      have hyA : y ∉ A := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        rw [hy] at this
        exact hlt.ne' this
      have hmaps : ∀ x ∈ insert y A, ψ x ∈ A := by
        intro x hx
        rw [Finset.mem_insert] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← h5]
        rcases hx with rfl | hx
        · rfl
        · exact hall x (Finset.mem_filter.mp hx).2
      have := Finset.card_le_card_of_injOn ψ hmaps hψ.injOn
      rw [Finset.card_insert_of_notMem hyA] at this
      omega
    · have := h1 y (g c) (g (W y)) hL (h3 _ _ (by rw [hg1, hg1]; exact hgt)) (by rw [hg2])
      rw [hg2] at this
      exact hne this.symm

/-! ### The reduction -/

/-- The active cell of token `i`. -/
def cellOf {n m : ℕ} (t : Fin n → Fin m) (i : Fin n) : Cell n m := (t i, Sum.inl i)

theorem cellOf_inj {n m : ℕ} (t : Fin n → Fin m) : Function.Injective (cellOf t) := by
  intro i j h
  simpa [cellOf] using (Prod.ext_iff.mp h).2

/-- A cell map carrying the padded colouring to the row colouring. -/
def Phi {n m : ℕ} (t : Fin n → Fin m) (π : Perm (Fin n)) : Cell n m → Cell n m
  | (c, Sum.inl i) => if t i = c then (t (π i), Sum.inl (π i)) else (c, Sum.inl i)
  | (c, Sum.inr j) => (c, Sum.inr j)

theorem Phi_inj {n m : ℕ} (t : Fin n → Fin m) (π : Perm (Fin n)) :
    Function.Injective (Phi t π) := by
  rintro ⟨c, i | j⟩ ⟨c', i' | j'⟩ h
  · simp only [Phi] at h
    split_ifs at h with h1 h2 h2
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      have hi := π.injective h.2
      subst hi
      rw [← h1, ← h2]
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨hc, hi⟩ := h
      subst hi
      exact absurd hc h2
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨hc, hi⟩ := h
      subst hi
      exact absurd hc.symm h1
    · exact h
  · simp only [Phi] at h
    split_ifs at h <;> simp at h
  · simp only [Phi] at h
    split_ifs at h <;> simp at h
  · exact h

theorem padded_eq_Phi {n m : ℕ} (s t : Fin n → Fin m) (π : Perm (Fin n)) (hs : s = t ∘ π)
    (x : Cell n m) : padded s t x = (Phi t π x).1 := by
  obtain ⟨c, i | j⟩ := x
  · simp only [padded, Phi]
    split_ifs <;> simp [hs]
  · rfl

theorem step1 {n m : ℕ} (s t : Fin n → Fin m) (π : Perm (Fin n)) (hs : s = t ∘ π)
    (l : List (Cell n m × Cell n m)) (hl : l.length ≤ n)
    (hG : RowGrouped (cellRank n) (padded s t ∘ sprod l)) :
    ∀ x, padded s t (sprod l x) = x.1 := by
  have hguard : ∀ c : Fin m, ∃ j : Fin (2 * n + 1), ∀ p ∈ l,
      ((c, Sum.inr j) : Cell n m) ≠ p.1 ∧ ((c, Sum.inr j) : Cell n m) ≠ p.2 :=
    fun c => exists_untouched l (fun j => ((c, Sum.inr j) : Cell n m))
      (by intro a b h; simpa using h) (by simp only [Fintype.card_fin]; omega)
  choose gj hgj using hguard
  let g : Fin m → Cell n m := fun c => (c, Sum.inr (gj c))
  let W : Cell n m → Fin m := padded s t ∘ sprod l
  have hW : ∀ c, W (g c) = c := by
    intro c
    show padded s t (sprod l (c, Sum.inr (gj c))) = c
    rw [sprod_fix l _ (hgj c)]
    rfl
  have htot : ∀ x y : Cell n m, RowLE (cellRank n) x y ∨ RowLE (cellRank n) y x := by
    intro x y
    unfold RowLE
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (cellRank n x.2) (cellRank n y.2) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  have h5 : ∀ x, W x = (Phi t π (sprod l x)).1 := fun x => padded_eq_Phi s t π hs _
  have hψ : Function.Injective (fun x => Phi t π (sprod l x)) :=
    (Phi_inj t π).comp (sprod l).injective
  intro x
  rcases htot x (g x.1) with hx | hx
  · exact rows_before (RowLE (cellRank n)) Prod.fst W g hG (fun _ => rfl) hW
      (fun x y h => Or.inl h) htot _ hψ h5 x.1 x rfl hx
  · exact rows_before (C := (Fin m)ᵒᵈ) (fun a b => RowLE (cellRank n) b a)
      (fun x => OrderDual.toDual x.1) (fun x => OrderDual.toDual (W x))
      (fun c => g (OrderDual.ofDual c))
      (fun a b c hab hbc hac =>
        ((hG c b a hbc hab (Eq.symm hac)).trans (Eq.symm hac) : W b = W a))
      (fun _ => rfl) (fun c => hW (OrderDual.ofDual c)) (fun a b h => Or.inl h)
      (fun a b => (htot a b).symm) _ hψ (fun x => h5 x) (OrderDual.toDual x.1) x rfl hx

theorem part2_mp {n m : ℕ} (s t : Fin n → Fin m) (π : Perm (Fin n)) (hs : s = t ∘ π)
    (k : ℕ) (hk : k ≤ n) (p : List (Cell n m × Cell n m)) (hp : p.length ≤ k)
    (hG : RowGrouped (cellRank n) (Exec (padded s t) p)) : Within s t k := by
  rw [exec_eq] at hG
  have h1 := step1 s t π hs p (hp.trans hk) hG
  obtain ⟨l', hl', h'⟩ := contract (cellOf t) (cellOf_inj t) (fun x : Cell n m => x.1) k p
    (padded s t) hp (funext h1) (by
      rintro ⟨c, i | j⟩ hb
      · by_cases h : t i = c
        · exact ⟨i, by simp [cellOf, h]⟩
        · exact absurd (by simp [padded, h]) hb
      · exact absurd rfl hb)
  refine ⟨l', hl', ?_⟩
  rw [exec_eq]
  have e1 : padded s t ∘ cellOf t = s := by
    funext i
    simp [padded, cellOf]
  rw [e1] at h'
  exact h'

theorem pad_swap {n m : ℕ} (s t : Fin n → Fin m) (a b : Fin n) :
    padded s t ∘ swap (cellOf t a) (cellOf t b) = padded (s ∘ swap a b) t := by
  funext x
  obtain ⟨c, i | j⟩ := x
  · by_cases h : t i = c
    · subst h
      show padded s t (swap (cellOf t a) (cellOf t b) (cellOf t i)) = _
      rw [(cellOf_inj t).swap_apply]
      simp [padded, cellOf]
    · have ha : ∀ a, ((c, Sum.inl i) : Cell n m) ≠ cellOf t a := by
        intro a e
        simp only [cellOf, Prod.mk.injEq, Sum.inl.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e2
        exact h e1.symm
      simp only [Function.comp_apply]
      rw [swap_apply_of_ne_of_ne (ha a) (ha b)]
      simp [padded, h]
  · have ha : ∀ a, ((c, Sum.inr j) : Cell n m) ≠ cellOf t a := by
      intro a e
      simp [cellOf] at e
    simp only [Function.comp_apply]
    rw [swap_apply_of_ne_of_ne (ha a) (ha b)]
    rfl

theorem exec_pad {n m : ℕ} (t : Fin n → Fin m) : ∀ (l : List (Fin n × Fin n))
    (s : Fin n → Fin m),
    Exec (padded s t) (l.map fun q => (cellOf t q.1, cellOf t q.2)) = padded (Exec s l) t := by
  intro l
  induction l with
  | nil =>
    intro s
    rfl
  | cons q l ih =>
    intro s
    obtain ⟨a, b⟩ := q
    show Exec (padded s t ∘ swap (cellOf t a) (cellOf t b)) _ =
      padded (Exec (s ∘ swap a b) l) t
    rw [pad_swap, ih]

theorem part2_mpr {n m : ℕ} (s t : Fin n → Fin m) (k : ℕ) (h : Within s t k) :
    ∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
      RowGrouped (cellRank n) (Exec (padded s t) p) := by
  obtain ⟨l, hl, he⟩ := h
  refine ⟨l.map fun q => (cellOf t q.1, cellOf t q.2), by simpa using hl, ?_⟩
  rw [exec_pad, he]
  have pt : ∀ x : Cell n m, padded t t x = x.1 := by
    rintro ⟨c, i | j⟩
    · simp [padded]
    · rfl
  have hle : ∀ x y : Cell n m, RowLE (cellRank n) x y → x.1 ≤ y.1 := by
    intro x y hxy
    rcases hxy with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  intro x y z hxy hyz hxz
  rw [pt] at hxz ⊢
  rw [pt] at hxz ⊢
  exact le_antisymm (hxz ▸ hle y z hyz) (hle x y hxy)

end MO358849

theorem OMA.solution : type_of% @OMA.S_mo_358849.main := by
  refine ⟨fun w => MO358849.part1 w, ?_⟩
  intro n m s t hπ k hk
  obtain ⟨π, hs⟩ := hπ
  refine ⟨?_, ⟨?_, MO358849.part2_mpr s t k⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  · rintro ⟨p, hp, hG⟩
    exact MO358849.part2_mp s t π hs k hk p hp hG
