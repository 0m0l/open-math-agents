import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H1.R1.H1.R1`

Proves `br(C_{2m}, C_{2m}) <= 2m` for all `m >= 5` (diagonal Yan-Peng 2024 without induction)
by proving:
1. No monochromatic `K_{m-1, m-1}` in any `C_{2m}`-free 2-coloring of `K_{2m, 2m}`,
2. Every `C_{>= 2m}`-free bipartite graph on `(2m, 2m)` with no empty `K_{m-1, m-1}` has at most
   `2m^2 - 1` edges (via `H1` and `H2`),
3. Every `C_{2m}`-free bipartite graph on `(2m, 2m)` containing some `C_{2c}` (`c >= m + 1`) has at
   most `2m^2 - 1` edges (`H3`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

private def IsBip {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

private noncomputable def bipEdges {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private def IsTwoConn {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce {w | w ≠ v}).Connected

private def gEG (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

/-! ### Part 1: Cycle builder & Bipartite Ore (`bip_ore_square`) -/

private lemma cycleGraph_adj_iff_aux {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ (a - b = 1 ∨ b - a = 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [h, h1])
    · right; exact Fin.ext (by rw [h, h1])
  · rintro (h | h)
    · left; rw [h, h1]
    · right; rw [h, h1]

private lemma cycle_of_alt {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (u : Fin m → V) (v : Fin m → V)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hdisj : ∀ i j : Fin m, u i ≠ v j)
    (h1 : ∀ i : Fin m, G.Adj (u i) (v i))
    (h2 : ∀ i : Fin m, G.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * m) ⊑ G := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  let f : Fin (2 * m) → V := fun t =>
    if t.val % 2 = 0 then u ⟨t.val / 2, by omega⟩ else v ⟨t.val / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have h := hu hab; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
    · exact False.elim (hdisj _ _ hab)
    · exact False.elim (hdisj _ _ hab.symm)
    · have h := hv hab; simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hfadj : ∀ a b : Fin (2 * m), (cycleGraph (2 * m)).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    have hstep : ∀ x y : Fin (2 * m), (y - x : Fin (2 * m)) = 1 → G.Adj (f x) (f y) := by
      intro x y hxy
      have hy : y.val = (x.val + 1) % (2 * m) := by
        have h1' : y = x + 1 := eq_add_of_sub_eq' hxy
        rw [h1']; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      dsimp only [f]
      by_cases hx : x.val % 2 = 0
      · have hy_odd : y.val % 2 = 1 := by
          have hlt : x.val + 1 < 2 * m := by omega
          rw [hy, Nat.mod_eq_of_lt hlt]; omega
        rw [if_pos hx, if_neg (by omega)]
        have hdiv : y.val / 2 = x.val / 2 := by
          have hlt : x.val + 1 < 2 * m := by omega
          rw [hy, Nat.mod_eq_of_lt hlt]; omega
        have heq : (⟨y.val / 2, by omega⟩ : Fin m) = ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
        rw [heq]; exact h1 _
      · have hy_even : y.val % 2 = 0 := by
          by_cases hlt : x.val + 1 < 2 * m
          · rw [hy, Nat.mod_eq_of_lt hlt]; omega
          · have : x.val + 1 = 2 * m := by omega
            rw [hy, this, Nat.mod_self]
        rw [if_neg hx, if_pos hy_even]
        have hdiv : y.val / 2 = (x.val / 2 + 1) % m := by
          by_cases hlt : x.val + 1 < 2 * m
          · rw [hy, Nat.mod_eq_of_lt hlt]
            have : x.val / 2 + 1 < m := by omega
            rw [Nat.mod_eq_of_lt this]; omega
          · have hlast : x.val + 1 = 2 * m := by omega
            rw [hy, hlast, Nat.mod_self]
            have : x.val / 2 + 1 = m := by omega
            rw [this, Nat.mod_self]
        have heq : (⟨y.val / 2, by omega⟩ : Fin m) = ⟨(x.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hdiv
        rw [heq]; exact h2 ⟨x.val / 2, by omega⟩
    rw [cycleGraph_adj_iff_aux (by omega)] at hab
    rcases hab with h1' | h2'
    · exact (hstep b a h1').symm
    · exact hstep a b h2'
  exact ⟨⟨⟨f, fun h => hfadj _ _ h⟩, hfinj⟩⟩

private lemma bip_ore_square {m : ℕ} (hm : 3 ≤ m)
    (G : SimpleGraph (Fin m ⊕ Fin m)) (hbip : IsBip G)
    (hore : ∀ (x y : Fin m), ¬ G.Adj (Sum.inl x) (Sum.inr y) →
      m + 1 ≤ (Finset.univ.filter (fun b : Fin m => G.Adj (Sum.inl x) (Sum.inr b))).card +
              (Finset.univ.filter (fun a : Fin m => G.Adj (Sum.inl a) (Sum.inr y))).card) :
    cycleGraph (2 * m) ⊑ G := by
  suffices hgen : ∀ miss : ℕ, ∀ H : SimpleGraph (Fin m ⊕ Fin m), IsBip H →
      (∀ (x y : Fin m), ¬ H.Adj (Sum.inl x) (Sum.inr y) →
        m + 1 ≤ (Finset.univ.filter (fun b : Fin m => H.Adj (Sum.inl x) (Sum.inr b))).card +
                (Finset.univ.filter (fun a : Fin m => H.Adj (Sum.inl a) (Sum.inr y))).card) →
      m * m - bipEdges H = miss → cycleGraph (2 * m) ⊑ H by
    exact hgen (m * m - bipEdges G) G hbip hore rfl
  haveI : NeZero (2 * m) := ⟨by omega⟩
  intro miss
  induction miss with
  | zero =>
    intro H _ _ hmiss
    have hcard : bipEdges H = m * m := by
      have hle : bipEdges H ≤ m * m := by
        unfold bipEdges
        calc (Finset.univ.filter fun p : Fin m × Fin m => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
            ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
          _ = m * m := by simp
      omega
    have hall : ∀ x y : Fin m, H.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      have heq : (Finset.univ.filter fun p : Fin m × Fin m => H.Adj (Sum.inl p.1) (Sum.inr p.2)) =
          Finset.univ := Finset.eq_univ_of_card _ (by unfold bipEdges at hcard; simpa using hcard)
      have hmem : (x, y) ∈ Finset.univ.filter (fun p : Fin m × Fin m => H.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
        rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
    exact cycle_of_alt hm (fun i => Sum.inl i) (fun i => Sum.inr i)
      Sum.inl_injective Sum.inr_injective (fun _ _ h => by cases h)
      (fun i => hall i i) (fun i => (hall _ i).symm)
  | succ k ih =>
    intro H hbipH horeH hmiss
    have hlt : bipEdges H < m * m := by omega
    have hex_ne : ∃ x y : Fin m, ¬ H.Adj (Sum.inl x) (Sum.inr y) := by
      by_contra hall; push Not at hall
      have : bipEdges H = m * m := by
        unfold bipEdges
        rw [Finset.filter_true_of_mem (fun p _ => hall p.1 p.2)]; simp
      omega
    obtain ⟨x0, y0, hnx0y0⟩ := hex_ne
    let H' : SimpleGraph (Fin m ⊕ Fin m) :=
      { Adj := fun u v => H.Adj u v ∨ (u = Sum.inl x0 ∧ v = Sum.inr y0) ∨ (u = Sum.inr y0 ∧ v = Sum.inl x0)
        symm := ⟨fun u v h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact H.loopless.irrefl u h
          · rw [h1] at h2; cases h2
          · rw [h1] at h2; cases h2⟩ }
    have hbipH' : IsBip H' := by
      intro u v h; rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbipH u v h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have horeH' : ∀ (x y : Fin m), ¬ H'.Adj (Sum.inl x) (Sum.inr y) →
        m + 1 ≤ (Finset.univ.filter (fun b : Fin m => H'.Adj (Sum.inl x) (Sum.inr b))).card +
                (Finset.univ.filter (fun a : Fin m => H'.Adj (Sum.inl a) (Sum.inr y))).card := by
      intro x y hna
      have hna' : ¬ H.Adj (Sum.inl x) (Sum.inr y) := fun h => hna (Or.inl h)
      have h1 := horeH x y hna'
      have hle1 : (Finset.univ.filter (fun b : Fin m => H.Adj (Sum.inl x) (Sum.inr b))).card ≤
                  (Finset.univ.filter (fun b : Fin m => H'.Adj (Sum.inl x) (Sum.inr b))).card :=
        Finset.card_le_card_of_injOn id (fun b hb => by
          rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢; exact ⟨Finset.mem_univ _, Or.inl hb.2⟩)
          (fun _ _ _ _ h => h)
      have hle2 : (Finset.univ.filter (fun a : Fin m => H.Adj (Sum.inl a) (Sum.inr y))).card ≤
                  (Finset.univ.filter (fun a : Fin m => H'.Adj (Sum.inl a) (Sum.inr y))).card :=
        Finset.card_le_card_of_injOn id (fun a ha => by
          rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, Or.inl ha.2⟩)
          (fun _ _ _ _ h => h)
      omega
    have hed' : bipEdges H' = bipEdges H + 1 := by
      unfold bipEdges
      rw [← Finset.card_insert_of_notMem (a := (x0, y0)) (by simp [hnx0y0])]
      apply Finset.card_bij (fun p _ => p)
      · intro ⟨x, y⟩ hp; simp [H'] at hp ⊢; tauto
      · intro a _ b _ h; exact h
      · intro ⟨x, y⟩ hp; refine ⟨(x, y), ?_, rfl⟩; simp [H'] at hp ⊢; tauto
    have hcyc' : cycleGraph (2 * m) ⊑ H' := ih H' hbipH' (fun x y h => by
      have h1 := horeH' x y h
      convert h1 using 1
      congr 1 <;> exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)) (by omega)
    obtain ⟨c⟩ := hcyc'
    by_cases huses : ∃ t : Fin (2 * m),
        (c.toHom t = Sum.inl x0 ∧ c.toHom (t + 1) = Sum.inr y0) ∨
        (c.toHom t = Sum.inr y0 ∧ c.toHom (t + 1) = Sum.inl x0)
    · obtain ⟨t0, ht0⟩ := huses
      have hstep_adj : ∀ s : Fin (2 * m), H'.Adj (c.toHom s) (c.toHom (s + 1)) := fun s =>
        c.toHom.map_rel ((cycleGraph_adj_iff_aux (by omega) s (s + 1)).mpr (Or.inr (add_sub_cancel_left s 1)))
      have hpath : ∃ (ux : Fin m → Fin m) (vy : Fin m → Fin m),
          Function.Injective ux ∧ Function.Injective vy ∧
          ux ⟨0, by omega⟩ = x0 ∧ vy ⟨m - 1, by omega⟩ = y0 ∧
          (∀ i : Fin m, H.Adj (Sum.inl (ux i)) (Sum.inr (vy i))) ∧
          (∀ i : Fin (m - 1), H.Adj (Sum.inr (vy ⟨i.val, by omega⟩)) (Sum.inl (ux ⟨i.val + 1, by omega⟩))) := by
        let p : Fin (2 * m) → Fin m ⊕ Fin m :=
          if c.toHom t0 = Sum.inl x0 ∧ c.toHom (t0 + 1) = Sum.inr y0 then
            fun k => c.toHom (t0 - ⟨k.val, k.isLt⟩)
          else
            fun k => c.toHom (t0 + 1 + ⟨k.val, k.isLt⟩)
        have hpinj : Function.Injective p := by
          intro a b hab
          dsimp only [p] at hab
          split_ifs at hab with hdir
          · have h1 := c.injective hab
            have : (⟨a.val, a.isLt⟩ : Fin (2 * m)) = ⟨b.val, b.isLt⟩ := sub_right_inj.mp h1
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · have h1 := c.injective hab
            have : (⟨a.val, a.isLt⟩ : Fin (2 * m)) = ⟨b.val, b.isLt⟩ := add_left_cancel h1
            exact Fin.ext (by simpa using congrArg Fin.val this)
        have hp0 : p ⟨0, by omega⟩ = Sum.inl x0 := by
          dsimp only [p]
          split_ifs with hdir
          · simp [hdir.1]
          · rcases ht0 with h | h
            · exact False.elim (hdir h)
            · simp [h.2]
        have hplast : p ⟨2 * m - 1, by omega⟩ = Sum.inr y0 := by
          dsimp only [p]
          split_ifs with hdir
          · have hsub : t0 - (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = t0 + 1 := by
              have h1 : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) + 1 = 0 := by
                apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
                dsimp; rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
              calc t0 - ⟨2 * m - 1, by omega⟩ = t0 + (- ⟨2 * m - 1, by omega⟩) := sub_eq_add_neg _ _
                _ = t0 + 1 := by congr 1; exact neg_eq_of_add_eq_zero_right h1
            dsimp only; rw [hsub]; exact hdir.2
          · rcases ht0 with h | h
            · exact False.elim (hdir h)
            · have hadd : t0 + 1 + (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) = t0 := by
                have h1 : (1 : Fin (2 * m)) + ⟨2 * m - 1, by omega⟩ = 0 := by
                  apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
                  dsimp; rw [show 1 + (2 * m - 1) = 2 * m by omega, Nat.mod_self]
                rw [add_assoc, h1, add_zero]
              dsimp only; rw [hadd]; exact h.1
        have hpadjH : ∀ k : Fin (2 * m - 1), H.Adj (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩) := by
          intro k
          have hadj' : H'.Adj (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩) := by
            dsimp only [p]
            split_ifs with hdir
            · have heq : t0 - (⟨k.val, by omega⟩ : Fin (2 * m)) =
                  (t0 - ⟨k.val + 1, by omega⟩) + 1 := by
                have h1 : (⟨k.val + 1, by omega⟩ : Fin (2 * m)) = ⟨k.val, by omega⟩ + 1 := by
                  apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
                  dsimp; rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * m)]
                rw [h1]; abel
              dsimp only; rw [heq]; exact (hstep_adj _).symm
            · have heq : t0 + 1 + (⟨k.val + 1, by omega⟩ : Fin (2 * m)) =
                  (t0 + 1 + ⟨k.val, by omega⟩) + 1 := by
                have h1 : (⟨k.val + 1, by omega⟩ : Fin (2 * m)) = ⟨k.val, by omega⟩ + 1 := by
                  apply Fin.ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
                  dsimp; rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * m)]
                rw [h1]; abel
              dsimp only; rw [heq]; exact hstep_adj _
          rcases hadj' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · have hk0 : (⟨k.val, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := hpinj (h1.trans hp0.symm)
            have hkl : (⟨k.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := hpinj (h2.trans hplast.symm)
            have h0v : k.val = 0 := congrArg Fin.val hk0
            have hlv : k.val + 1 = 2 * m - 1 := congrArg Fin.val hkl
            omega
          · have hkl : (⟨k.val, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := hpinj (h1.trans hplast.symm)
            have hlv : k.val = 2 * m - 1 := congrArg Fin.val hkl
            have := k.isLt; omega
        have hpar : ∀ k : ℕ, ∀ hk : k < 2 * m,
            (k % 2 = 0 → ∃ x : Fin m, p ⟨k, hk⟩ = Sum.inl x) ∧
            (k % 2 = 1 → ∃ y : Fin m, p ⟨k, hk⟩ = Sum.inr y) := by
          intro k
          induction k with
          | zero => intro hk; exact ⟨fun _ => ⟨x0, hp0⟩, fun h => by omega⟩
          | succ j ihj =>
            intro hk
            have hprev := ihj (by omega)
            have hadj := hpadjH ⟨j, by omega⟩
            have hbp := hbipH _ _ hadj
            constructor
            · intro hev
              obtain ⟨y, hy⟩ := hprev.2 (by omega)
              rw [hy] at hbp
              rcases hbp with ⟨hL, _⟩ | ⟨_, hL⟩
              · simp at hL
              · cases hpj : p ⟨j + 1, hk⟩ with
                | inl x => exact ⟨x, rfl⟩
                | inr y' => rw [hpj] at hL; simp at hL
            · intro hodd
              obtain ⟨x, hx⟩ := hprev.1 (by omega)
              rw [hx] at hbp
              rcases hbp with ⟨_, hR⟩ | ⟨hR, _⟩
              · cases hpj : p ⟨j + 1, hk⟩ with
                | inl x' => rw [hpj] at hR; simp at hR
                | inr y => exact ⟨y, rfl⟩
              · simp at hR
        let ux : Fin m → Fin m := fun i => (hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega) |>.choose
        let vy : Fin m → Fin m := fun i => (hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega) |>.choose
        have hux : ∀ i : Fin m, p ⟨2 * i.val, by have := i.isLt; omega⟩ = Sum.inl (ux i) :=
          fun i => ((hpar (2 * i.val) (by have := i.isLt; omega)).1 (by omega)).choose_spec
        have hvy : ∀ i : Fin m, p ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = Sum.inr (vy i) :=
          fun i => ((hpar (2 * i.val + 1) (by have := i.isLt; omega)).2 (by omega)).choose_spec
        refine ⟨ux, vy, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          have := hpinj ((hux a).trans ((congrArg Sum.inl hab).trans (hux b).symm))
          have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
        · intro a b hab
          have := hpinj ((hvy a).trans ((congrArg Sum.inr hab).trans (hvy b).symm))
          have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
        · have h1 := hux ⟨0, by omega⟩; dsimp only at h1; simp only [mul_zero] at h1; rw [hp0] at h1; exact Sum.inl.inj h1.symm
        · have h1 := hvy ⟨m - 1, by omega⟩
          have heq : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hplast] at h1; exact Sum.inr.inj h1.symm
        · intro i; have hi := i.isLt; have := hpadjH ⟨2 * i.val, by omega⟩; rw [hux i, hvy i] at this; exact this
        · intro i
          have hi := i.isLt
          have := hpadjH ⟨2 * i.val + 1, by omega⟩
          have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (⟨i.val, by omega⟩ : Fin m).val + 1, by omega⟩ := rfl
          have h2 : (⟨2 * i.val + 1 + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (⟨i.val + 1, by omega⟩ : Fin m).val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2, hvy ⟨i.val, by omega⟩, hux ⟨i.val + 1, by omega⟩] at this; exact this
      obtain ⟨ux, vy, hux_inj, hvy_inj, hux0, hvylast, h1, h2⟩ := hpath
      let A := Finset.univ.filter (fun i : Fin m => H.Adj (Sum.inl x0) (Sum.inr (vy i)))
      let B := Finset.univ.filter (fun i : Fin m => H.Adj (Sum.inl (ux i)) (Sum.inr y0))
      have hAcard : A.card = (Finset.univ.filter (fun b : Fin m => H.Adj (Sum.inl x0) (Sum.inr b))).card := by
        apply Finset.card_bij (fun i _ => vy i)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact hvy_inj h
        · intro b hb
          obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hvy_inj b
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩
      have hBcard : B.card = (Finset.univ.filter (fun a : Fin m => H.Adj (Sum.inl a) (Sum.inr y0))).card := by
        apply Finset.card_bij (fun i _ => ux i)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact hux_inj h
        · intro a ha
          obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hux_inj a
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
      have hsum : m + 1 ≤ A.card + B.card := by rw [hAcard, hBcard]; exact horeH x0 y0 hnx0y0
      have hinter : (A ∩ B).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : (A ∪ B).card ≤ m := by
          calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        have hun := Finset.card_union_add_card_inter A B
        rw [hemp, Finset.card_empty] at hun; omega
      obtain ⟨j, hj⟩ := hinter
      have hjA : H.Adj (Sum.inl x0) (Sum.inr (vy j)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
      have hjB : H.Adj (Sum.inl (ux j)) (Sum.inr y0) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      have hj0 : 0 < j.val := by
        by_contra h0; have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hux0] at hjB; exact hnx0y0 hjB
      have hjl : j.val < m - 1 := by
        by_contra hl; have hjlt := j.isLt; have : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, hvylast] at hjA; exact hnx0y0 hjA
      let U : Fin m → Fin m ⊕ Fin m := fun t =>
        if t.val ≤ j.val then Sum.inl (ux t)
        else Sum.inl (ux ⟨m - 1 - (t.val - (j.val + 1)), by omega⟩)
      let W : Fin m → Fin m ⊕ Fin m := fun t =>
        if t.val < j.val then Sum.inr (vy t)
        else Sum.inr (vy ⟨m - 1 - (t.val - j.val), by omega⟩)
      refine cycle_of_alt hm U W ?_ ?_ ?_ ?_ ?_
      · intro a b hab; dsimp only [U] at hab
        split_ifs at hab with ha hb hb
        · exact hux_inj (Sum.inl.inj hab)
        · have := congrArg Fin.val (hux_inj (Sum.inl.inj hab)); dsimp at this; omega
        · have := congrArg Fin.val (hux_inj (Sum.inl.inj hab)); dsimp at this; omega
        · have := congrArg Fin.val (hux_inj (Sum.inl.inj hab)); dsimp at this; exact Fin.ext (by omega)
      · intro a b hab; dsimp only [W] at hab
        split_ifs at hab with ha hb hb
        · exact hvy_inj (Sum.inr.inj hab)
        · have := congrArg Fin.val (hvy_inj (Sum.inr.inj hab)); dsimp at this; omega
        · have := congrArg Fin.val (hvy_inj (Sum.inr.inj hab)); dsimp at this; omega
        · have := congrArg Fin.val (hvy_inj (Sum.inr.inj hab)); dsimp at this; exact Fin.ext (by omega)
      · intro a b h; dsimp only [U, W] at h; split_ifs at h <;> cases h
      · intro t; dsimp only [U, W]
        by_cases ht1 : t.val < j.val
        · rw [if_pos (by omega), if_pos ht1]; exact h1 t
        · by_cases ht2 : t.val = j.val
          · rw [if_pos (by omega), if_neg ht1]
            have hte : t = j := Fin.ext ht2
            have hye : (⟨m - 1 - (t.val - j.val), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hye, hte, hvylast]; exact hjB
          · rw [if_neg (by omega), if_neg ht1]
            have h2' := h2 ⟨m - 1 - (t.val - j.val), by omega⟩
            have he2 : (⟨m - 1 - (t.val - (j.val + 1)), by omega⟩ : Fin m) =
                ⟨(⟨m - 1 - (t.val - j.val), by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [he2]; exact h2'.symm
      · intro t; dsimp only [U, W]
        by_cases ht1 : t.val < j.val
        · rw [if_pos ht1]
          have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [if_pos (by omega)]
          have h2' := h2 ⟨t.val, by omega⟩
          have he2 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(⟨t.val, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [he2]; exact h2'
        · by_cases ht2 : t.val = m - 1
          · rw [if_neg ht1]
            have hmod : (t.val + 1) % m = 0 := by rw [ht2, show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [if_pos (by omega)]
            have he1 : (⟨m - 1 - (t.val - j.val), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
            have he2 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod
            rw [he1, he2, hux0]; exact hjA.symm
          · rw [if_neg ht1]
            have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [if_neg (by omega)]
            have he : (⟨m - 1 - ((t.val + 1) % m - (j.val + 1)), by omega⟩ : Fin m) =
                ⟨m - 1 - (t.val - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [he]; exact (h1 _).symm
    · push Not at huses
      refine ⟨⟨⟨c.toHom, ?_⟩, c.injective⟩⟩
      intro a b hab
      have h' := c.toHom.map_rel hab
      rcases h' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · rw [cycleGraph_adj_iff_aux (by omega)] at hab
        rcases hab with hba | hab'
        · have : a = b + 1 := eq_add_of_sub_eq' hba
          exact False.elim ((huses b).2 h2 (by rw [← this]; exact h1))
        · have : b = a + 1 := eq_add_of_sub_eq' hab'
          exact False.elim ((huses a).1 h1 (by rw [← this]; exact h2))
      · rw [cycleGraph_adj_iff_aux (by omega)] at hab
        rcases hab with hba | hab'
        · have : a = b + 1 := eq_add_of_sub_eq' hba
          exact False.elim ((huses b).1 h2 (by rw [← this]; exact h1))
        · have : b = a + 1 := eq_add_of_sub_eq' hab'
          exact False.elim ((huses a).2 h1 (by rw [← this]; exact h2))

/-! ### Part 2: No monochromatic `K_{m-1, m-1}` (`no_mono_K_m1`) -/

private lemma complete_K_mm_has_C2m {m a b : ℕ} (hm : 3 ≤ m)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a)) (T : Finset (Fin b)) (hS : m ≤ S.card) (hT : m ≤ T.card)
    (hcomp : ∀ x ∈ S, ∀ y ∈ T, G.Adj (Sum.inl x) (Sum.inr y)) :
    cycleGraph (2 * m) ⊑ G := by
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hT
  let eS := S'.equivFinOfCardEq hS'card
  let eT := T'.equivFinOfCardEq hT'card
  refine cycle_of_alt hm (fun i => Sum.inl (eS.symm i).val) (fun i => Sum.inr (eT.symm i).val) ?_ ?_
    (fun _ _ h => by cases h) ?_ ?_
  · intro i j h; exact eS.symm.injective (Subtype.ext (Sum.inl.inj h))
  · intro i j h; exact eT.symm.injective (Subtype.ext (Sum.inr.inj h))
  · intro i; exact hcomp _ (hS'sub (eS.symm i).2) _ (hT'sub (eT.symm i).2)
  · intro i; exact (hcomp _ (hS'sub (eS.symm _).2) _ (hT'sub (eT.symm i).2)).symm

private lemma almost_complete_has_C2m {m a b : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G)
    (S : Finset (Fin a)) (T : Finset (Fin b))
    (hS : m + 1 ≤ S.card) (hT : m ≤ T.card)
    (hdeg : ∀ y ∈ T, (S.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1) :
    cycleGraph (2 * m) ⊑ G := by
  obtain ⟨S1, hS1sub, hS1card⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨T1, hT1sub, hT1card⟩ := Finset.exists_subset_card_eq hT
  have hdeg1 : ∀ y ∈ T1, (S1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1 := by
    intro y hy
    calc (S1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card
        ≤ (S.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hS1sub)
      _ ≤ 1 := hdeg y (hT1sub hy)
  let nondeg : Fin a → ℕ := fun x => (T1.filter (fun y => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card
  have hS1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨xbad, hxbad, hxbad_max⟩ := Finset.exists_max_image S1 nondeg hS1ne
  let S2 := S1.erase xbad
  have hS2card : S2.card = m := by rw [Finset.card_erase_of_mem hxbad, hS1card]; omega
  have htot : ∑ x ∈ S1, nondeg x ≤ m := by
    have hsw : ∑ x ∈ S1, nondeg x = ∑ y ∈ T1, (S1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card := by
      simp only [nondeg, Finset.card_filter]
      exact Finset.sum_comm
    rw [hsw]
    calc ∑ y ∈ T1, (S1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card
        ≤ ∑ _y ∈ T1, 1 := Finset.sum_le_sum (fun y hy => hdeg1 y hy)
      _ = m := by simp [hT1card]
  have hnd_S2 : ∀ x ∈ S2, 2 * nondeg x ≤ m := by
    intro x hx
    have hxS1 : x ∈ S1 := Finset.mem_of_mem_erase hx
    have hxne : x ≠ xbad := (Finset.mem_erase.mp hx).1
    have hpair : nondeg x + nondeg xbad ≤ ∑ u ∈ S1, nondeg u := by
      have hsub : ({x, xbad} : Finset (Fin a)) ⊆ S1 := by
        intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
      calc nondeg x + nondeg xbad = ∑ u ∈ ({x, xbad} : Finset (Fin a)), nondeg u := by
            rw [Finset.sum_pair hxne]
        _ ≤ ∑ u ∈ S1, nondeg u := Finset.sum_le_sum_of_subset hsub
    have hle := hxbad_max x hxS1
    omega
  let eS := S2.equivFinOfCardEq hS2card
  let eT := T1.equivFinOfCardEq hT1card
  let H : SimpleGraph (Fin m ⊕ Fin m) :=
    { Adj := fun u v => match u, v with
        | Sum.inl i, Sum.inr j => G.Adj (Sum.inl (eS.symm i).val) (Sum.inr (eT.symm j).val)
        | Sum.inr j, Sum.inl i => G.Adj (Sum.inl (eS.symm i).val) (Sum.inr (eT.symm j).val)
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
      loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
  have hbipH : IsBip H := by
    intro u v h; cases u <;> cases v <;> simp [H] at h ⊢
  have horeH : ∀ x y : Fin m, ¬ H.Adj (Sum.inl x) (Sum.inr y) →
      m + 1 ≤ (Finset.univ.filter (fun j : Fin m => H.Adj (Sum.inl x) (Sum.inr j))).card +
              (Finset.univ.filter (fun i : Fin m => H.Adj (Sum.inl i) (Sum.inr y))).card := by
    intro i j _
    have hdx : (Finset.univ.filter (fun q : Fin m => H.Adj (Sum.inl i) (Sum.inr q))).card =
        m - nondeg (eS.symm i).val := by
      have hcomp : (Finset.univ.filter (fun q : Fin m => H.Adj (Sum.inl i) (Sum.inr q))).card +
          (Finset.univ.filter (fun q : Fin m => ¬ H.Adj (Sum.inl i) (Sum.inr q))).card = m := by
        rw [Finset.card_filter_add_card_filter_not]; simp
      have hneg : (Finset.univ.filter (fun q : Fin m => ¬ H.Adj (Sum.inl i) (Sum.inr q))).card =
          nondeg (eS.symm i).val := by
        apply Finset.card_bij (fun q _ => (eT.symm q).val)
        · intro q hq; exact Finset.mem_filter.mpr ⟨(eT.symm q).2, (Finset.mem_filter.mp hq).2⟩
        · intro q1 _ q2 _ heq; exact eT.symm.injective (Subtype.ext heq)
        · intro y hy
          have hyT1 : y ∈ T1 := (Finset.mem_filter.mp hy).1
          refine ⟨eT ⟨y, hyT1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp [H]; simp [(Finset.mem_filter.mp hy).2]
          · simp
      omega
    have hdy : m - 1 ≤ (Finset.univ.filter (fun p : Fin m => H.Adj (Sum.inl p) (Sum.inr j))).card := by
      have hcomp : (Finset.univ.filter (fun p : Fin m => H.Adj (Sum.inl p) (Sum.inr j))).card +
          (Finset.univ.filter (fun p : Fin m => ¬ H.Adj (Sum.inl p) (Sum.inr j))).card = m := by
        rw [Finset.card_filter_add_card_filter_not]; simp
      have hneg : (Finset.univ.filter (fun p : Fin m => ¬ H.Adj (Sum.inl p) (Sum.inr j))).card ≤ 1 := by
        have hle1 := hdeg1 (eT.symm j).val (eT.symm j).2
        have hle2 : (Finset.univ.filter (fun p : Fin m => ¬ H.Adj (Sum.inl p) (Sum.inr j))).card ≤
            (S1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr (eT.symm j).val))).card := by
          apply Finset.card_le_card_of_injOn (fun p => (eS.symm p).val)
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_of_mem_erase (eS.symm p).2, hp.2⟩
          · intro p1 _ p2 _ heq; exact eS.symm.injective (Subtype.ext heq)
        omega
      omega
    have h2nd := hnd_S2 (eS.symm i).val (eS.symm i).2
    omega
  have hcycH : cycleGraph (2 * m) ⊑ H := bip_ore_square (by omega) H hbipH horeH
  let emb : H ↪g G :=
    { toFun := Sum.elim (fun i => Sum.inl (eS.symm i).val) (fun j => Sum.inr (eT.symm j).val)
      inj' := by
        intro u v huv; cases u <;> cases v <;> simp at huv
        · exact congrArg Sum.inl huv
        · exact congrArg Sum.inr huv
      map_rel_iff' := by
        intro u v; cases u <;> cases v
        · dsimp [H]; simp only [iff_false]; intro h; change G.Adj (Sum.inl _) (Sum.inl _) at h
          rcases hbip _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp at h2
          · simp at h1
        · dsimp [H]; rfl
        · dsimp [H]; exact G.adj_comm _ _
        · dsimp [H]; simp only [iff_false]; intro h; change G.Adj (Sum.inr _) (Sum.inr _) at h
          rcases hbip _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · simp at h2 }
  exact hcycH.trans ⟨⟨emb.toHom, emb.injective⟩⟩

private lemma greedy_alt_path {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (U W : Finset α) (k : ℕ) (hk : 1 ≤ k)
    (hU : k + 1 ≤ U.card) (hW : k + 2 ≤ W.card)
    (u0 uend : α) (hu0 : u0 ∈ U) (huend : uend ∈ U) (hne : u0 ≠ uend)
    (hmiss : ∀ u ∈ U, (W.filter (fun w => ¬ adj u w)).card ≤ 1) :
    ∃ (us : Fin (k + 1) → α) (ws : Fin k → α),
      Function.Injective us ∧ Function.Injective ws ∧
      (∀ i, us i ∈ U) ∧ (∀ j, ws j ∈ W) ∧
      us ⟨0, by omega⟩ = u0 ∧ us ⟨k, by omega⟩ = uend ∧
      (∀ j : Fin k, adj (us ⟨j.val, by omega⟩) (ws j) ∧ adj (us ⟨j.val + 1, by omega⟩) (ws j)) := by
  let Urem := (U.erase u0).erase uend
  have hUrem : k - 1 ≤ Urem.card := by
    have h1 : uend ∈ U.erase u0 := Finset.mem_erase.mpr ⟨hne.symm, huend⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hu0]; omega
  obtain ⟨Umid, hUmid_sub, hUmid_card⟩ := Finset.exists_subset_card_eq hUrem
  let eM := Umid.equivFinOfCardEq hUmid_card
  let us : Fin (k + 1) → α := fun i =>
    if h0 : i.val = 0 then u0
    else if hk' : i.val = k then uend
    else (eM.symm ⟨i.val - 1, by omega⟩).val
  have hus_mem : ∀ i, us i ∈ U := by
    intro i; dsimp only [us]
    split_ifs with h0 hk'
    · exact hu0
    · exact huend
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hUmid_sub (eM.symm _).2))
  have hus_inj : Function.Injective us := by
    intro a b hab; dsimp only [us] at hab
    split_ifs at hab with ha0 hb0 hbk hak hb0' hbk' ha0' hbk''
    · exact Fin.ext (by omega)
    · exact False.elim (hne hab)
    · have hmem := hUmid_sub (eM.symm ⟨b.val - 1, by have := b.isLt; omega⟩).2
      rw [← hab] at hmem; exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 rfl)
    · exact False.elim (hne hab.symm)
    · exact Fin.ext (by omega)
    · have hmem := hUmid_sub (eM.symm ⟨b.val - 1, by have := b.isLt; omega⟩).2
      rw [← hab] at hmem; exact False.elim ((Finset.mem_erase.mp hmem).1 rfl)
    · have hmem := hUmid_sub (eM.symm ⟨a.val - 1, by have := a.isLt; omega⟩).2
      rw [hab] at hmem; exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 rfl)
    · have hmem := hUmid_sub (eM.symm ⟨a.val - 1, by have := a.isLt; omega⟩).2
      rw [hab] at hmem; exact False.elim ((Finset.mem_erase.mp hmem).1 rfl)
    · have h1 := eM.symm.injective (Subtype.ext hab)
      have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
  have hbuild : ∀ t : ℕ, ∀ ht : t ≤ k,
      ∃ ws : Fin t → α, Function.Injective ws ∧ (∀ j, ws j ∈ W) ∧
        (∀ j : Fin t, adj (us ⟨j.val, by have := j.isLt; omega⟩) (ws j) ∧ adj (us ⟨j.val + 1, by have := j.isLt; omega⟩) (ws j)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun a => Fin.elim0 a, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ s ihs =>
      intro hs
      obtain ⟨ws, hwinj, hwmem, hwadj⟩ := ihs (by omega)
      let used : Finset α := Finset.univ.image ws
      let bad1 : Finset α := W.filter (fun w => ¬ adj (us ⟨s, by omega⟩) w)
      let bad2 : Finset α := W.filter (fun w => ¬ adj (us ⟨s + 1, by omega⟩) w)
      let forb : Finset α := used ∪ bad1 ∪ bad2
      have hforb_card : forb.card < W.card := by
        have h1 : used.card ≤ s := by
          calc used.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
            _ = s := by simp
        have h2 : bad1.card ≤ 1 := hmiss _ (hus_mem _)
        have h3 : bad2.card ≤ 1 := hmiss _ (hus_mem _)
        have h4 : forb.card ≤ used.card + bad1.card + bad2.card := by
          calc forb.card ≤ (used ∪ bad1).card + bad2.card := Finset.card_union_le _ _
            _ ≤ used.card + bad1.card + bad2.card := by have := Finset.card_union_le used bad1; omega
        omega
      have hex_w : (W \ forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : W ⊆ forb := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub; omega
      obtain ⟨wnew, hwnew⟩ := hex_w
      have hwnewW : wnew ∈ W := (Finset.mem_sdiff.mp hwnew).1
      have hwnewF : wnew ∉ forb := (Finset.mem_sdiff.mp hwnew).2
      have hwnew_not_used : wnew ∉ used := fun h => hwnewF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hwnew_adj1 : adj (us ⟨s, by omega⟩) wnew := by
        by_contra hna; exact hwnewF (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwnewW, hna⟩)))
      have hwnew_adj2 : adj (us ⟨s + 1, by omega⟩) wnew := by
        by_contra hna; exact hwnewF (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwnewW, hna⟩))
      let ws' : Fin (s + 1) → α := fun j => if hj : j.val < s then ws ⟨j.val, hj⟩ else wnew
      refine ⟨ws', ?_, ?_, ?_⟩
      · intro a b hab; dsimp only [ws'] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hwinj hab); dsimp at this; exact Fin.ext (by omega)
        · exact False.elim (hwnew_not_used (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩))
        · exact False.elim (hwnew_not_used (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩))
        · exact Fin.ext (by omega)
      · intro j; dsimp only [ws']; split_ifs with hj; exact hwmem _; exact hwnewW
      · intro j; dsimp only [ws']; split_ifs with hj
        · exact hwadj ⟨j.val, hj⟩
        · have hjs : j.val = s := by omega
          have he1 : (⟨j.val, by omega⟩ : Fin (k + 1)) = ⟨s, by omega⟩ := Fin.ext hjs
          have he2 : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) = ⟨s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [he1, he2]; exact ⟨hwnew_adj1, hwnew_adj2⟩
  obtain ⟨ws, hwinj, hwmem, hwadj⟩ := hbuild k le_rfl
  exact ⟨us, ws, hus_inj, hwinj, hus_mem, hwmem, by simp [us], by dsimp only [us]; rw [dif_neg (by omega), dif_pos rfl], hwadj⟩

private lemma greedy_two_disjoint_edges_C2m {m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)))
    (A X1 B' Y1 : Finset (Fin (2 * m)))
    (hdisjX : Disjoint A X1) (hdisjY : Disjoint B' Y1)
    (hA : m ≤ A.card) (hB : m ≤ B'.card)
    (hX1 : X1.card = m - 1) (hY1 : Y1.card = m - 1)
    (hmissA : ∀ x ∈ A, (Y1.filter (fun y => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1)
    (hmissB : ∀ y ∈ B', (X1.filter (fun x => ¬ G.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1)
    (a1 a2 b1 b2 : Fin (2 * m)) (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha12 : a1 ≠ a2)
    (hb1 : b1 ∈ B') (hb2 : b2 ∈ B') (hb12 : b1 ≠ b2)
    (he1 : G.Adj (Sum.inl a1) (Sum.inr b1)) (he2 : G.Adj (Sum.inl a2) (Sum.inr b2)) :
    cycleGraph (2 * m) ⊑ G := by
  set k1 := (m - 1) / 2
  set k2 := m - 1 - k1
  have hk1 : 2 ≤ k1 := by omega
  have hk2 : 2 ≤ k2 := by omega
  have hk1_ub : k1 + 2 ≤ m - 1 := by omega
  have hk2_ub : k2 + 2 ≤ m - 1 := by omega
  obtain ⟨us, ys, hus_inj, hys_inj, hus_mem, hys_mem, hu0, huk1, huadj⟩ :=
    greedy_alt_path (fun x y => G.Adj (Sum.inl x) (Sum.inr y)) A Y1 k1 (by omega)
      (by omega) (by omega) a1 a2 ha1 ha2 ha12 hmissA
  obtain ⟨bs, xs, hbs_inj, hxs_inj, hbs_mem, hxs_mem, hb0, hbk2, hbadj⟩ :=
    greedy_alt_path (fun y x => G.Adj (Sum.inl x) (Sum.inr y)) B' X1 k2 (by omega)
      (by omega) (by omega) b2 b1 hb2 hb1 hb12.symm hmissB
  -- Combine `us (0..k1)` in `A`, `ys (0..k1-1)` in `Y1`, `bs (0..k2)` in `B'`, `xs (0..k2-1)` in `X1`!
  -- `X`-sequence of length `m = (k1 + 1) + k2`: `us 0, ..., us k1, xs 0, ..., xs (k2 - 1)`
  -- `Y`-sequence of length `m = k1 + (k2 + 1)`: `ys 0, ..., ys (k1 - 1), bs 0, ..., bs k2`
  let U : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
    if hi : i.val ≤ k1 then Sum.inl (us ⟨i.val, by omega⟩)
    else Sum.inl (xs ⟨i.val - (k1 + 1), by omega⟩)
  let V : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
    if hi : i.val < k1 then Sum.inr (ys ⟨i.val, hi⟩)
    else Sum.inr (bs ⟨i.val - k1, by omega⟩)
  refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
  · intro i j hij; dsimp only [U] at hij
    split_ifs at hij with hi hj hj
    · have := congrArg Fin.val (hus_inj (Sum.inl.inj hij)); dsimp at this; exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hdisjX (hus_mem _) (by rw [Sum.inl.inj hij]; exact hxs_mem _))
    · exact False.elim (Finset.disjoint_left.mp hdisjX (hus_mem _) (by rw [← Sum.inl.inj hij]; exact hxs_mem _))
    · have := congrArg Fin.val (hxs_inj (Sum.inl.inj hij)); dsimp at this; exact Fin.ext (by omega)
  · intro i j hij; dsimp only [V] at hij
    split_ifs at hij with hi hj hj
    · have := congrArg Fin.val (hys_inj (Sum.inr.inj hij)); dsimp at this; exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hdisjY (hbs_mem _) (by rw [← Sum.inr.inj hij]; exact hys_mem _))
    · exact False.elim (Finset.disjoint_left.mp hdisjY (hbs_mem _) (by rw [Sum.inr.inj hij]; exact hys_mem _))
    · have := congrArg Fin.val (hbs_inj (Sum.inr.inj hij)); dsimp at this; exact Fin.ext (by omega)
  · intro i; dsimp only [U, V]
    by_cases hi1 : i.val < k1
    · rw [dif_pos (by omega), dif_pos hi1]; exact (huadj ⟨i.val, hi1⟩).1
    · by_cases hi2 : i.val = k1
      · rw [dif_pos (by omega), dif_neg hi1]
        have he1' : (⟨i.val, by omega⟩ : Fin (k1 + 1)) = ⟨k1, by omega⟩ := Fin.ext hi2
        have he2' : (⟨i.val - k1, by omega⟩ : Fin (k2 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he1', he2', huk1, hb0]; exact he2
      · rw [dif_neg (by omega), dif_neg hi1]
        have h := (hbadj ⟨i.val - (k1 + 1), by omega⟩).2
        have he : (⟨(⟨i.val - (k1 + 1), by omega⟩ : Fin k2).val + 1, by omega⟩ : Fin (k2 + 1)) =
            ⟨i.val - k1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he] at h; exact h
  · intro i; dsimp only [U, V]
    by_cases hi1 : i.val < k1
    · rw [dif_pos hi1]
      have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dif_pos (by omega)]
      have h := (huadj ⟨i.val, hi1⟩).2
      have he : (⟨(i.val + 1) % m, by omega⟩ : Fin (k1 + 1)) = ⟨i.val + 1, by omega⟩ := Fin.ext hmod
      rw [he]; exact h.symm
    · by_cases hi2 : i.val = m - 1
      · rw [dif_neg hi1]
        have hmod : (i.val + 1) % m = 0 := by rw [hi2, show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [dif_pos (by omega)]
        have he1' : (⟨i.val - k1, by omega⟩ : Fin (k2 + 1)) = ⟨k2, by omega⟩ := Fin.ext (by dsimp; omega)
        have he2' : (⟨(i.val + 1) % m, by omega⟩ : Fin (k1 + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [he1', he2', hbk2, hu0]; exact he1.symm
      · rw [dif_neg hi1]
        have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega)]
        have h := (hbadj ⟨i.val - k1, by omega⟩).1
        have he : (⟨(i.val + 1) % m - (k1 + 1), by omega⟩ : Fin k2) = ⟨i.val - k1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he]; exact h.symm

private lemma no_disjoint_edges_star {α : Type*} [DecidableEq α]
    (P : α → α → Prop) (A B : Finset α) (hAne : A.Nonempty)
    (hno : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B, a1 ≠ a2 → b1 ≠ b2 → ¬ (P a1 b1 ∧ P a2 b2)) :
    (∃ a0 ∈ A, ∀ a ∈ A, a ≠ a0 → ∀ b ∈ B, ¬ P a b) ∨
    (∃ b0 ∈ B, ∀ b ∈ B, b ≠ b0 → ∀ a ∈ A, ¬ P a b) := by
  by_cases hex : ∃ a ∈ A, ∃ b ∈ B, P a b
  · obtain ⟨a0, ha0, b0, hb0, hP0⟩ := hex
    by_cases hall_a0 : ∀ a ∈ A, a ≠ a0 → ∀ b ∈ B, ¬ P a b
    · exact Or.inl ⟨a0, ha0, hall_a0⟩
    · push Not at hall_a0
      obtain ⟨a1, ha1, ha10, b1, hb1, hP1⟩ := hall_a0
      have hb10 : b1 = b0 := by
        by_contra hne; exact hno a0 ha0 a1 ha1 b0 hb0 b1 hb1 ha10.symm (Ne.symm hne) ⟨hP0, hP1⟩
      rw [hb10] at hP1
      right; refine ⟨b0, hb0, fun b hb hbb0 a ha hPab => ?_⟩
      by_cases haa0 : a = a0
      · rw [haa0] at hPab; exact hno a0 ha0 a1 ha1 b hb b0 hb0 ha10.symm hbb0 ⟨hPab, hP1⟩
      · exact hno a0 ha0 a ha b0 hb0 b hb (Ne.symm haa0) (Ne.symm hbb0) ⟨hP0, hPab⟩
  · push Not at hex
    obtain ⟨a0, ha0⟩ := hAne
    exact Or.inl ⟨a0, ha0, fun a ha _ b hb => hex a ha b hb⟩

private lemma K_m1_plus_one_side_attach {m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)))
    (X1 Y1 : Finset (Fin (2 * m))) (hX1 : X1.card = m - 1) (hY1 : m ≤ Y1.card)
    (hcomp : ∀ x ∈ X1, ∀ y ∈ Y1, G.Adj (Sum.inl x) (Sum.inr y))
    (x0 : Fin (2 * m)) (hx0 : x0 ∉ X1)
    (y1 y2 : Fin (2 * m)) (hy1 : y1 ∈ Y1) (hy2 : y2 ∈ Y1) (hy12 : y1 ≠ y2)
    (h1 : G.Adj (Sum.inl x0) (Sum.inr y1)) (h2 : G.Adj (Sum.inl x0) (Sum.inr y2)) :
    cycleGraph (2 * m) ⊑ G := by
  let Yrem := (Y1.erase y1).erase y2
  have hYrem : m - 2 ≤ Yrem.card := by
    have h2' : y2 ∈ Y1.erase y1 := Finset.mem_erase.mpr ⟨hy12.symm, hy2⟩
    rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem hy1]; omega
  obtain ⟨Ym, hYm_sub, hYm_card⟩ := Finset.exists_subset_card_eq hYrem
  let eX := X1.equivFinOfCardEq hX1
  let eY := Ym.equivFinOfCardEq hYm_card
  -- `U`: `x0, eX 0, ..., eX (m-2)`; `V`: `y1, eY 0, ..., eY (m-3), y2`
  let U : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
    if hi : i.val = 0 then Sum.inl x0 else Sum.inl (eX.symm ⟨i.val - 1, by omega⟩).val
  let V : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
    if hi0 : i.val = 0 then Sum.inr y1
    else if hil : i.val = m - 1 then Sum.inr y2
    else Sum.inr (eY.symm ⟨i.val - 1, by have := i.isLt; omega⟩).val
  refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
  · intro i j hij; dsimp only [U] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact False.elim (hx0 (by rw [Sum.inl.inj hij]; exact (eX.symm _).2))
    · exact False.elim (hx0 (by rw [← Sum.inl.inj hij]; exact (eX.symm _).2))
    · have := congrArg Fin.val (eX.symm.injective (Subtype.ext (Sum.inl.inj hij))); dsimp at this; exact Fin.ext (by omega)
  · intro i j hij; dsimp only [V] at hij
    split_ifs at hij with hi0 hj0 hjl hil hj0' hjl' hi0' hjl''
    · exact Fin.ext (by omega)
    · exact False.elim (hy12 (Sum.inr.inj hij))
    · have hm' := hYm_sub (eY.symm ⟨j.val - 1, by have := j.isLt; omega⟩).2; rw [← Sum.inr.inj hij] at hm'
      exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hm')).1 rfl)
    · exact False.elim (hy12 (Sum.inr.inj hij).symm)
    · exact Fin.ext (by omega)
    · have hm' := hYm_sub (eY.symm ⟨j.val - 1, by have := j.isLt; omega⟩).2; rw [← Sum.inr.inj hij] at hm'
      exact False.elim ((Finset.mem_erase.mp hm').1 rfl)
    · have hm' := hYm_sub (eY.symm ⟨i.val - 1, by have := i.isLt; omega⟩).2; rw [Sum.inr.inj hij] at hm'
      exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hm')).1 rfl)
    · have hm' := hYm_sub (eY.symm ⟨i.val - 1, by have := i.isLt; omega⟩).2; rw [Sum.inr.inj hij] at hm'
      exact False.elim ((Finset.mem_erase.mp hm').1 rfl)
    · have := congrArg Fin.val (eY.symm.injective (Subtype.ext (Sum.inr.inj hij))); dsimp at this; exact Fin.ext (by omega)
  · intro i; dsimp only [U, V]
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0, dif_pos hi0]; exact h1
    · by_cases hil : i.val = m - 1
      · rw [dif_neg hi0, dif_neg hi0, dif_pos hil]; exact hcomp _ (eX.symm _).2 _ hy2
      · rw [dif_neg hi0, dif_neg hi0, dif_neg hil]
        exact hcomp _ (eX.symm _).2 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hYm_sub (eY.symm _).2)))
  · intro i; dsimp only [U, V]
    by_cases hi0 : i.val = 0
    · rw [dif_pos hi0, dif_neg (by rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega)]
      exact (hcomp _ (eX.symm _).2 _ hy1).symm
    · by_cases hil : i.val = m - 1
      · rw [dif_neg hi0, dif_pos hil]
        have hmod : (i.val + 1) % m = 0 := by rw [hil, show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [dif_pos hmod]; exact h2.symm
      · rw [dif_neg hi0, dif_neg hil]
        have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega)]
        exact (hcomp _ (eX.symm _).2 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hYm_sub (eY.symm _).2)))).symm

private lemma K_m1_both_sides_attach {m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)))
    (X1 Y1 : Finset (Fin (2 * m))) (hX1 : X1.card = m - 1) (hY1 : Y1.card = m - 1)
    (hcomp : ∀ x ∈ X1, ∀ y ∈ Y1, G.Adj (Sum.inl x) (Sum.inr y))
    (A1 : Finset (Fin (2 * m))) (hA1disj : Disjoint A1 X1)
    (hA1deg : ∀ x ∈ A1, 2 ≤ (Y1.filter (fun y => G.Adj (Sum.inl x) (Sum.inr y))).card)
    (hA1ne : A1.Nonempty)
    (y0 : Fin (2 * m)) (hy0 : y0 ∉ Y1)
    (hy0deg : 2 ≤ ((X1 ∪ A1).filter (fun x => G.Adj (Sum.inl x) (Sum.inr y0))).card) :
    cycleGraph (2 * m) ⊑ G := by
  let S := (X1 ∪ A1).filter (fun x => G.Adj (Sum.inl x) (Sum.inr y0))
  have hSge : 2 ≤ S.card := by simpa only [S, Finset.filter_congr_decidable] using hy0deg
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hu1_adj : G.Adj (Sum.inl u1) (Sum.inr y0) := (Finset.mem_filter.mp hu1).2
  have hu2_adj : G.Adj (Sum.inl u2) (Sum.inr y0) := (Finset.mem_filter.mp hu2).2
  have hu1_in : u1 ∈ X1 ∨ u1 ∈ A1 := Finset.mem_union.mp (Finset.mem_filter.mp hu1).1
  have hu2_in : u2 ∈ X1 ∨ u2 ∈ A1 := Finset.mem_union.mp (Finset.mem_filter.mp hu2).1
  -- Case 1: One of `u1, u2` is in `A1` and the other is in `X1`: `a0 - y0 - x_a - (all X1, Y1) - y_a - a0`!
  have hcase_mixed : ∀ (a0 x_a : Fin (2 * m)), a0 ∈ A1 → x_a ∈ X1 →
      G.Adj (Sum.inl a0) (Sum.inr y0) → G.Adj (Sum.inl x_a) (Sum.inr y0) →
      cycleGraph (2 * m) ⊑ G := by
    intro a0 x_a ha0 hxa ha0y0 hxay0
    have hya_ge : 2 ≤ (Y1.filter (fun y => G.Adj (Sum.inl a0) (Sum.inr y))).card := by simpa only [Finset.filter_congr_decidable] using hA1deg a0 ha0
    obtain ⟨y_a, hya⟩ := Finset.card_pos.mp (by omega : 0 < (Y1.filter (fun y => G.Adj (Sum.inl a0) (Sum.inr y))).card)
    have hyaY1 : y_a ∈ Y1 := (Finset.mem_filter.mp hya).1
    have hyaAdj : G.Adj (Sum.inl a0) (Sum.inr y_a) := (Finset.mem_filter.mp hya).2
    let Xr := X1.erase x_a
    let Yr := Y1.erase y_a
    have hXr : Xr.card = m - 2 := by rw [Finset.card_erase_of_mem hxa, hX1]; omega
    have hYr : Yr.card = m - 2 := by rw [Finset.card_erase_of_mem hyaY1, hY1]; omega
    let eX := Xr.equivFinOfCardEq hXr
    let eY := Yr.equivFinOfCardEq hYr
    have ha0nX1 : a0 ∉ X1 := Finset.disjoint_left.mp hA1disj ha0
    -- `U`: `a0, x_a, eX 0, ..., eX (m-3)`; `V`: `y0, eY 0, ..., eY (m-3), y_a`
    let U : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inl a0
      else if hi1 : i.val = 1 then Sum.inl x_a
      else Sum.inl (eX.symm ⟨i.val - 2, by have := i.isLt; omega⟩).val
    let V : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inr y0
      else if hil : i.val = m - 1 then Sum.inr y_a
      else Sum.inr (eY.symm ⟨i.val - 1, by have := i.isLt; omega⟩).val
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro i j hij; dsimp only [U] at hij
      split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi0' hj1''
      · exact Fin.ext (by omega)
      · exact False.elim (ha0nX1 (by rw [Sum.inl.inj hij]; exact hxa))
      · exact False.elim (ha0nX1 (by rw [Sum.inl.inj hij]; exact Finset.mem_of_mem_erase (eX.symm _).2))
      · exact False.elim (ha0nX1 (by rw [← Sum.inl.inj hij]; exact hxa))
      · exact Fin.ext (by omega)
      · exact False.elim ((Finset.mem_erase.mp (eX.symm _).2).1 (Sum.inl.inj hij).symm)
      · exact False.elim (ha0nX1 (by rw [← Sum.inl.inj hij]; exact Finset.mem_of_mem_erase (eX.symm _).2))
      · exact False.elim ((Finset.mem_erase.mp (eX.symm _).2).1 (Sum.inl.inj hij))
      · have := congrArg Fin.val (eX.symm.injective (Subtype.ext (Sum.inl.inj hij))); dsimp at this; exact Fin.ext (by omega)
    · intro i j hij; dsimp only [V] at hij
      split_ifs at hij with hi0 hj0 hjl hil hj0' hjl' hi0' hjl''
      · exact Fin.ext (by omega)
      · exact False.elim (hy0 (by rw [Sum.inr.inj hij]; exact hyaY1))
      · exact False.elim (hy0 (by rw [Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (eY.symm _).2))
      · exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; exact hyaY1))
      · exact Fin.ext (by omega)
      · exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij).symm)
      · exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (eY.symm _).2))
      · exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij))
      · have := congrArg Fin.val (eY.symm.injective (Subtype.ext (Sum.inr.inj hij))); dsimp at this; exact Fin.ext (by omega)
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0, dif_pos hi0]; exact ha0y0
      · by_cases hi1 : i.val = 1
        · rw [dif_neg hi0, dif_pos hi1, dif_neg hi0, dif_neg (by omega)]
          exact hcomp x_a hxa _ (Finset.mem_of_mem_erase (eY.symm _).2)
        · by_cases hil : i.val = m - 1
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hi0, dif_pos hil]
            exact hcomp _ (Finset.mem_of_mem_erase (eX.symm _).2) y_a hyaY1
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hi0, dif_neg hil]
            exact hcomp _ (Finset.mem_of_mem_erase (eX.symm _).2) _ (Finset.mem_of_mem_erase (eY.symm _).2)
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        have hmod : (i.val + 1) % m = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_pos hmod]; exact hxay0.symm
      · by_cases hil : i.val = m - 1
        · rw [dif_neg hi0, dif_pos hil]
          have hmod : (i.val + 1) % m = 0 := by rw [hil, show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [dif_pos hmod]; exact hyaAdj.symm
        · rw [dif_neg hi0, dif_neg hil]
          have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact (hcomp _ (Finset.mem_of_mem_erase (eX.symm _).2) _ (Finset.mem_of_mem_erase (eY.symm _).2)).symm
  rcases hu1_in with hu1X | hu1A <;> rcases hu2_in with hu2X | hu2A
  · -- Both `u1, u2 ∈ X1`, and pick any `a0 ∈ A1` with two neighbors `y_a ≠ y_b ∈ Y1`!
    obtain ⟨a0, ha0⟩ := hA1ne
    have hyab_ge : 2 ≤ (Y1.filter (fun y => G.Adj (Sum.inl a0) (Sum.inr y))).card := by simpa only [Finset.filter_congr_decidable] using hA1deg a0 ha0
    obtain ⟨ya, hya, yb, hyb, hyab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Y1.filter (fun y => G.Adj (Sum.inl a0) (Sum.inr y))).card)
    have hyaY1 : ya ∈ Y1 := (Finset.mem_filter.mp hya).1
    have hybY1 : yb ∈ Y1 := (Finset.mem_filter.mp hyb).1
    have hyaAdj : G.Adj (Sum.inl a0) (Sum.inr ya) := (Finset.mem_filter.mp hya).2
    have hybAdj : G.Adj (Sum.inl a0) (Sum.inr yb) := (Finset.mem_filter.mp hyb).2
    have ha0nX1 : a0 ∉ X1 := Finset.disjoint_left.mp hA1disj ha0
    let Xr := (X1.erase u1).erase u2
    let Yr := (Y1.erase ya).erase yb
    have hXr : Xr.card = m - 3 := by
      have h2' : u2 ∈ X1.erase u1 := Finset.mem_erase.mpr ⟨hu12.symm, hu2X⟩
      rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem hu1X, hX1]; omega
    have hYr : Yr.card = m - 3 := by
      have h2' : yb ∈ Y1.erase ya := Finset.mem_erase.mpr ⟨hyab.symm, hybY1⟩
      rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem hyaY1, hY1]; omega
    let eX := Xr.equivFinOfCardEq hXr
    let eY := Yr.equivFinOfCardEq hYr
    -- `U`: `a0, u1, u2, eX 0, ..., eX (m-4)`; `V`: `ya, y0, eY 0, ..., eY (m-4), yb`
    let U : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inl a0
      else if hi1 : i.val = 1 then Sum.inl u1
      else if hi2 : i.val = 2 then Sum.inl u2
      else Sum.inl (eX.symm ⟨i.val - 3, by have := i.isLt; omega⟩).val
    let V : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inr ya
      else if hi1 : i.val = 1 then Sum.inr y0
      else if hil : i.val = m - 1 then Sum.inr yb
      else Sum.inr (eY.symm ⟨i.val - 2, by have := i.isLt; omega⟩).val
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro i j hij; dsimp only [U] at hij
      split_ifs at hij <;> first
        | exact Fin.ext (by omega)
        | exact False.elim (ha0nX1 (by rw [Sum.inl.inj hij]; assumption))
        | exact False.elim (ha0nX1 (by rw [← Sum.inl.inj hij]; assumption))
        | exact False.elim (ha0nX1 (by rw [Sum.inl.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eX.symm _).2)))
        | exact False.elim (ha0nX1 (by rw [← Sum.inl.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eX.symm _).2)))
        | exact False.elim (hu12 (Sum.inl.inj hij))
        | exact False.elim (hu12 (Sum.inl.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eX.symm _).2)).1 (Sum.inl.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eX.symm _).2)).1 (Sum.inl.inj hij))
        | exact False.elim ((Finset.mem_erase.mp (eX.symm _).2).1 (Sum.inl.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (eX.symm _).2).1 (Sum.inl.inj hij))
        | (have := congrArg Fin.val (eX.symm.injective (Subtype.ext (Sum.inl.inj hij))); dsimp at this; exact Fin.ext (by omega))
    · intro i j hij; dsimp only [V] at hij
      split_ifs at hij <;> first
        | exact Fin.ext (by omega)
        | exact False.elim (hy0 (by rw [Sum.inr.inj hij]; assumption))
        | exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; assumption))
        | exact False.elim (hy0 (by rw [Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2)))
        | exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2)))
        | exact False.elim (hyab (Sum.inr.inj hij))
        | exact False.elim (hyab (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eY.symm _).2)).1 (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eY.symm _).2)).1 (Sum.inr.inj hij))
        | exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij))
        | (have := congrArg Fin.val (eY.symm.injective (Subtype.ext (Sum.inr.inj hij))); dsimp at this; exact Fin.ext (by omega))
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0, dif_pos hi0]; exact hyaAdj
      · by_cases hi1 : i.val = 1
        · rw [dif_neg hi0, dif_pos hi1, dif_neg hi0, dif_pos hi1]; exact hu1_adj
        · by_cases hi2 : i.val = 2
          · rw [dif_neg hi0, dif_neg hi1, dif_pos hi2, dif_neg hi0, dif_neg hi1, dif_neg (by omega)]
            exact hcomp u2 hu2X _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2))
          · by_cases hil : i.val = m - 1
            · rw [dif_neg hi0, dif_neg hi1, dif_neg hi2, dif_neg hi0, dif_neg hi1, dif_pos hil]
              exact hcomp _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eX.symm _).2)) yb hybY1
            · rw [dif_neg hi0, dif_neg hi1, dif_neg hi2, dif_neg hi0, dif_neg hi1, dif_neg hil]
              exact hcomp _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eX.symm _).2))
                _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2))
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        have hmod : (i.val + 1) % m = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_pos hmod]; exact (hcomp u1 hu1X ya hyaY1).symm
      · by_cases hi1 : i.val = 1
        · rw [dif_neg hi0, dif_pos hi1]
          have hmod : (i.val + 1) % m = 2 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega), dif_neg (by omega), dif_pos hmod]; exact hu2_adj.symm
        · by_cases hil : i.val = m - 1
          · rw [dif_neg hi0, dif_neg hi1, dif_pos hil]
            have hmod : (i.val + 1) % m = 0 := by rw [hil, show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [dif_pos hmod]; exact hybAdj.symm
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hil]
            have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            exact (hcomp _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eX.symm _).2))
              _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2))).symm
  · exact hcase_mixed u2 u1 hu2A hu1X hu2_adj hu1_adj
  · exact hcase_mixed u1 u2 hu1A hu2X hu1_adj hu2_adj
  · -- Both `u1, u2 ∈ A1`: pick distinct `ya ∈ N_{Y1}(u1)`, `yb ∈ N_{Y1}(u2)`, plus `m - 2` vertices of `X1`!
    have hya_ge : 2 ≤ (Y1.filter (fun y => G.Adj (Sum.inl u1) (Sum.inr y))).card := by simpa only [Finset.filter_congr_decidable] using hA1deg u1 hu1A
    obtain ⟨ya, hya⟩ := Finset.card_pos.mp (by omega : 0 < (Y1.filter (fun y => G.Adj (Sum.inl u1) (Sum.inr y))).card)
    have hyaY1 : ya ∈ Y1 := (Finset.mem_filter.mp hya).1
    have hyaAdj : G.Adj (Sum.inl u1) (Sum.inr ya) := (Finset.mem_filter.mp hya).2
    have hS2 : 1 ≤ ((Y1.filter (fun y => G.Adj (Sum.inl u2) (Sum.inr y))).erase ya).card := by
      have h2 := hA1deg u2 hu2A
      have h2' : 2 ≤ (Y1.filter (fun y => G.Adj (Sum.inl u2) (Sum.inr y))).card := by simpa only [Finset.filter_congr_decidable] using h2
      by_cases h : ya ∈ Y1.filter (fun y => G.Adj (Sum.inl u2) (Sum.inr y))
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨yb, hyb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS2)
    have hyab : ya ≠ yb := (Finset.mem_erase.mp hyb).1.symm
    have hyb' := Finset.mem_of_mem_erase hyb
    have hybY1 : yb ∈ Y1 := (Finset.mem_filter.mp hyb').1
    have hybAdj : G.Adj (Sum.inl u2) (Sum.inr yb) := (Finset.mem_filter.mp hyb').2
    obtain ⟨Xr, hXr_sub, hXr_card⟩ := Finset.exists_subset_card_eq (by rw [hX1]; omega : m - 2 ≤ X1.card)
    let Yr := (Y1.erase ya).erase yb
    have hYr : Yr.card = m - 3 := by
      have h2' : yb ∈ Y1.erase ya := Finset.mem_erase.mpr ⟨hyab.symm, hybY1⟩
      rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem hyaY1, hY1]; omega
    let eX := Xr.equivFinOfCardEq hXr_card
    let eY := Yr.equivFinOfCardEq hYr
    have hu1nX1 : u1 ∉ X1 := Finset.disjoint_left.mp hA1disj hu1A
    have hu2nX1 : u2 ∉ X1 := Finset.disjoint_left.mp hA1disj hu2A
    -- `U`: `u1, u2, eX 0, ..., eX (m-3)`; `V`: `y0, yb, eY 0, ..., eY (m-4), ya`
    let U : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inl u1
      else if hi1 : i.val = 1 then Sum.inl u2
      else Sum.inl (eX.symm ⟨i.val - 2, by have := i.isLt; omega⟩).val
    let V : Fin m → Fin (2 * m) ⊕ Fin (2 * m) := fun i =>
      if hi0 : i.val = 0 then Sum.inr y0
      else if hi1 : i.val = 1 then Sum.inr yb
      else if hil : i.val = m - 1 then Sum.inr ya
      else Sum.inr (eY.symm ⟨i.val - 2, by have := i.isLt; omega⟩).val
    refine cycle_of_alt (by omega) U V ?_ ?_ (fun _ _ h => by dsimp only [U, V] at h; split_ifs at h <;> cases h) ?_ ?_
    · intro i j hij; dsimp only [U] at hij
      split_ifs at hij <;> first
        | exact Fin.ext (by omega)
        | exact False.elim (hu12 (Sum.inl.inj hij))
        | exact False.elim (hu12 (Sum.inl.inj hij).symm)
        | exact False.elim (hu1nX1 (by rw [Sum.inl.inj hij]; exact hXr_sub (eX.symm _).2))
        | exact False.elim (hu1nX1 (by rw [← Sum.inl.inj hij]; exact hXr_sub (eX.symm _).2))
        | exact False.elim (hu2nX1 (by rw [Sum.inl.inj hij]; exact hXr_sub (eX.symm _).2))
        | exact False.elim (hu2nX1 (by rw [← Sum.inl.inj hij]; exact hXr_sub (eX.symm _).2))
        | (have := congrArg Fin.val (eX.symm.injective (Subtype.ext (Sum.inl.inj hij))); dsimp at this; exact Fin.ext (by omega))
    · intro i j hij; dsimp only [V] at hij
      split_ifs at hij <;> first
        | exact Fin.ext (by omega)
        | exact False.elim (hy0 (by rw [Sum.inr.inj hij]; assumption))
        | exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; assumption))
        | exact False.elim (hy0 (by rw [Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2)))
        | exact False.elim (hy0 (by rw [← Sum.inr.inj hij]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2)))
        | exact False.elim (hyab (Sum.inr.inj hij))
        | exact False.elim (hyab (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eY.symm _).2)).1 (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (Finset.mem_of_mem_erase (eY.symm _).2)).1 (Sum.inr.inj hij))
        | exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij).symm)
        | exact False.elim ((Finset.mem_erase.mp (eY.symm _).2).1 (Sum.inr.inj hij))
        | (have := congrArg Fin.val (eY.symm.injective (Subtype.ext (Sum.inr.inj hij))); dsimp at this; exact Fin.ext (by omega))
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0, dif_pos hi0]; exact hu1_adj
      · by_cases hi1 : i.val = 1
        · rw [dif_neg hi0, dif_pos hi1, dif_neg hi0, dif_pos hi1]; exact hybAdj
        · by_cases hil : i.val = m - 1
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hi0, dif_neg hi1, dif_pos hil]
            exact hcomp _ (hXr_sub (eX.symm _).2) ya hyaY1
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hi0, dif_neg hi1, dif_neg hil]
            exact hcomp _ (hXr_sub (eX.symm _).2) _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2))
    · intro i; dsimp only [U, V]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        have hmod : (i.val + 1) % m = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega), dif_pos hmod]; exact hu2_adj.symm
      · by_cases hi1 : i.val = 1
        · rw [dif_neg hi0, dif_pos hi1]
          have hmod : (i.val + 1) % m = 2 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact (hcomp _ (hXr_sub (eX.symm _).2) yb hybY1).symm
        · by_cases hil : i.val = m - 1
          · rw [dif_neg hi0, dif_neg hi1, dif_pos hil]
            have hmod : (i.val + 1) % m = 0 := by rw [hil, show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [dif_pos hmod]; exact hyaAdj.symm
          · rw [dif_neg hi0, dif_neg hi1, dif_neg hil]
            have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg (by omega), dif_neg (by omega)]
            exact (hcomp _ (hXr_sub (eX.symm _).2) _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eY.symm _).2))).symm

private lemma swap_bip_eq {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (hbip : IsBip G) :
    ∃ G' : SimpleGraph (Fin b ⊕ Fin a), IsBip G' ∧
      (∀ x y, G'.Adj (Sum.inl y) (Sum.inr x) ↔ G.Adj (Sum.inl x) (Sum.inr y)) ∧
      (∀ k, cycleGraph k ⊑ G' ↔ cycleGraph k ⊑ G) ∧
      bipEdges G' = bipEdges G := by
  let e : Fin b ⊕ Fin a ≃ Fin a ⊕ Fin b := Equiv.sumComm (Fin b) (Fin a)
  let G' : SimpleGraph (Fin b ⊕ Fin a) := G.comap e
  have hiso : G' ≃g G := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · intro u v h; have := hbip (e u) (e v) h
    cases u <;> cases v <;> simp [e] at this ⊢
  · intro x y; exact G.adj_comm _ _
  · intro k; exact ⟨fun hc => hc.trans ⟨⟨hiso.toHom, hiso.injective⟩⟩, fun hc => hc.trans ⟨⟨hiso.symm.toHom, hiso.symm.injective⟩⟩⟩
  · unfold bipEdges
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro ⟨y, x⟩ hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.adj_comm _ _).mp (Finset.mem_filter.mp hp).2⟩
    · intro ⟨y1, x1⟩ _ ⟨y2, x2⟩ _ h; cases h; rfl
    · intro ⟨x, y⟩ hp; exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.adj_comm _ _).mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩

private lemma no_mono_K_m1 {m : ℕ} (hm : 5 ≤ m)
    (R B : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)))
    (hbipR : IsBip R) (hbipB : IsBip B)
    (hpart : ∀ x y : Fin (2 * m), R.Adj (Sum.inl x) (Sum.inr y) ↔ ¬ B.Adj (Sum.inl x) (Sum.inr y))
    (hnoR : ¬ (cycleGraph (2 * m) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * m) ⊑ B))
    (X1 Y1 : Finset (Fin (2 * m))) (hX1 : X1.card = m - 1) (hY1 : Y1.card = m - 1)
    (hcompB : ∀ x ∈ X1, ∀ y ∈ Y1, B.Adj (Sum.inl x) (Sum.inr y)) : False := by
  let A := Finset.univ \ X1
  let B' := Finset.univ \ Y1
  have hAcard : A.card = m + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hX1]; omega
  have hB'card : B'.card = m + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hY1]; omega
  let A1 := A.filter (fun x => 2 ≤ (Y1.filter (fun y => B.Adj (Sum.inl x) (Sum.inr y))).card)
  let X1' := X1 ∪ A1
  let B1 := B'.filter (fun y => 2 ≤ (X1'.filter (fun x => B.Adj (Sum.inl x) (Sum.inr y))).card)
  -- Core handler assuming `B1 = ∅` (so every `y ∈ B'` has `<= 1` blue neighbor in `X1'`!):
  have hcore : ∀ (R0 B0 : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m))),
      IsBip R0 → IsBip B0 →
      (∀ x y, R0.Adj (Sum.inl x) (Sum.inr y) ↔ ¬ B0.Adj (Sum.inl x) (Sum.inr y)) →
      ¬ (cycleGraph (2 * m) ⊑ R0) → ¬ (cycleGraph (2 * m) ⊑ B0) →
      ∀ (X0 Y0 : Finset (Fin (2 * m))), X0.card = m - 1 → Y0.card = m - 1 →
      (∀ x ∈ X0, ∀ y ∈ Y0, B0.Adj (Sum.inl x) (Sum.inr y)) →
      (∀ y ∈ (Finset.univ \ Y0),
        ((X0 ∪ (Finset.univ \ X0).filter (fun x => 2 ≤ (Y0.filter (fun y' => B0.Adj (Sum.inl x) (Sum.inr y'))).card)).filter
          (fun x => B0.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1) → False := by
    intro R0 B0 hbipR0 hbipB0 hpart0 hnoR0 hnoB0 X0 Y0 hX0 hY0 hcomp0 hB1empty
    let A0 := Finset.univ \ X0
    let B0' := Finset.univ \ Y0
    let A01 := A0.filter (fun x => 2 ≤ (Y0.filter (fun y => B0.Adj (Sum.inl x) (Sum.inr y))).card)
    have hA0card : A0.card = m + 1 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hX0]; omega
    have hB0'card : B0'.card = m + 1 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hY0]; omega
    have hdisjA01 : Disjoint A01 X0 := by
      rw [Finset.disjoint_left]; intro x hx hxX0
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 hxX0
    have hX1'card : (X0 ∪ A01).card = m - 1 + A01.card := by
      rw [Finset.card_union_of_disjoint hdisjA01.symm, hX0]
    by_cases hA01_ge2 : 2 ≤ A01.card
    · -- Case 1: `|X0 ∪ A01| >= m + 1`, apply `almost_complete_has_C2m` to `R0` on `(X0 ∪ A01, B0')`!
      apply hnoR0
      refine almost_complete_has_C2m hm R0 hbipR0 (X0 ∪ A01) B0' (by omega) (by omega) ?_
      intro y hy
      have heq : ((X0 ∪ A01).filter (fun x => ¬ R0.Adj (Sum.inl x) (Sum.inr y))) =
          ((X0 ∪ A01).filter (fun x => B0.Adj (Sum.inl x) (Sum.inr y))) := by
        ext x; simp [hpart0]
      rw [heq]; exact hB1empty y hy
    · -- Case 2 (`|A01| = 0`) and Case 3 (`|A01| = 1`): `A' = A0 \ A01` has `|A'| >= m`!
      let A' := A0 \ A01
      have hA'card : m ≤ A'.card := by
        have hsub : A01 ⊆ A0 := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]; omega
      have hdisjA'X0 : Disjoint A' X0 := by
        rw [Finset.disjoint_left]; intro x hx hxX0
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxX0
      have hdisjB0'Y0 : Disjoint B0' Y0 := Finset.sdiff_disjoint
      have hmissA' : ∀ x ∈ A', (Y0.filter (fun y => ¬ R0.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1 := by
        intro x hx
        have hxA0 : x ∈ A0 := (Finset.mem_sdiff.mp hx).1
        have hxnA01 : x ∉ A01 := (Finset.mem_sdiff.mp hx).2
        have hlt : (Y0.filter (fun y => B0.Adj (Sum.inl x) (Sum.inr y))).card < 2 := by
          by_contra hge; exact hxnA01 (Finset.mem_filter.mpr ⟨hxA0, by omega⟩)
        have heq : Y0.filter (fun y => ¬ R0.Adj (Sum.inl x) (Sum.inr y)) =
            Y0.filter (fun y => B0.Adj (Sum.inl x) (Sum.inr y)) := by ext y; simp [hpart0]
        rw [heq]; omega
      have hmissB0' : ∀ y ∈ B0', (X0.filter (fun x => ¬ R0.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1 := by
        intro y hy
        have h1 := hB1empty y hy
        have heq : X0.filter (fun x => ¬ R0.Adj (Sum.inl x) (Sum.inr y)) =
            X0.filter (fun x => B0.Adj (Sum.inl x) (Sum.inr y)) := by ext x; simp [hpart0]
        rw [heq]
        calc (X0.filter (fun x => B0.Adj (Sum.inl x) (Sum.inr y))).card
            ≤ ((X0 ∪ A01).filter (fun x => B0.Adj (Sum.inl x) (Sum.inr y))).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
          _ ≤ 1 := h1
      have hno_disj : ∀ a1 ∈ A', ∀ a2 ∈ A', ∀ b1 ∈ B0', ∀ b2 ∈ B0',
          a1 ≠ a2 → b1 ≠ b2 → ¬ (R0.Adj (Sum.inl a1) (Sum.inr b1) ∧ R0.Adj (Sum.inl a2) (Sum.inr b2)) := by
        intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 ha12 hb12 ⟨he1, he2⟩
        exact hnoR0 (greedy_two_disjoint_edges_C2m hm R0 A' X0 B0' Y0 hdisjA'X0 hdisjB0'Y0
          hA'card (by omega) hX0 hY0 hmissA' hmissB0' a1 a2 b1 b2 ha1 ha2 ha12 hb1 hb2 hb12 he1 he2)
      rcases no_disjoint_edges_star (fun a b => R0.Adj (Sum.inl a) (Sum.inr b)) A' B0'
          (Finset.card_pos.mp (by omega)) hno_disj with ⟨a_star, ha_star, hstarA⟩ | ⟨b_star, hb_star, hstarB⟩
      · -- All red edges in `(A', B0')` hit `a_star`: `(A' \ {a_star}, B0')` is a blue complete bipartite graph!
        let A'' := A'.erase a_star
        have hA''B0' : ∀ x ∈ A'', ∀ y ∈ B0', B0.Adj (Sum.inl x) (Sum.inr y) := by
          intro x hx y hy
          have hnr := hstarA x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1 y hy
          exact of_not_not ((not_iff_not.mpr (hpart0 x y)).mp hnr)
        by_cases hA''ge : m ≤ A''.card
        · exact hnoB0 (complete_K_mm_has_C2m (by omega) B0 A'' B0' hA''ge (by omega) hA''B0')
        · -- `|A''| = m - 1`, `|B0'| = m + 1`, so `|X \ A''| = m + 1`, and every `x ∈ X \ A''` has `<= 1` blue neighbor in `B0'`!
          have hA''eq : A''.card = m - 1 := by
            have h1 : A''.card = A'.card - 1 := Finset.card_erase_of_mem ha_star
            omega
          let Xrem := Finset.univ \ A''
          have hXrem : Xrem.card = m + 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [hA''eq]; omega
          have hdegXrem : ∀ x ∈ Xrem, (B0'.filter (fun y => ¬ R0.Adj (Sum.inl x) (Sum.inr y))).card ≤ 1 := by
            intro x hx
            have hxnA'' : x ∉ A'' := (Finset.mem_sdiff.mp hx).2
            have heq : B0'.filter (fun y => ¬ R0.Adj (Sum.inl x) (Sum.inr y)) =
                B0'.filter (fun y => B0.Adj (Sum.inl x) (Sum.inr y)) := by ext y; simp [hpart0]
            rw [heq]
            by_contra hgt; push Not at hgt
            obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp hgt
            exact hnoB0 (K_m1_plus_one_side_attach hm B0 A'' B0' hA''eq (by omega) hA''B0'
              x hxnA'' y1 y2 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 hy12
              (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
          -- Swap `R0` to apply `almost_complete_has_C2m` on `(B0', Xrem)`!
          obtain ⟨R0s, hbipR0s, hadjR0s, hcycR0s, _⟩ := swap_bip_eq R0 hbipR0
          apply hnoR0; rw [← hcycR0s (2 * m)]
          refine almost_complete_has_C2m hm R0s hbipR0s B0' Xrem (by omega) (by omega) ?_
          intro x hx
          have heq : B0'.filter (fun y => ¬ R0s.Adj (Sum.inl y) (Sum.inr x)) =
              B0'.filter (fun y => ¬ R0.Adj (Sum.inl x) (Sum.inr y)) := by ext y; simp [hadjR0s]
          rw [heq]; exact hdegXrem x hx
      · -- All red edges in `(A', B0')` hit `b_star`: `(A', B0' \ {b_star})` is a blue `K_{>= m, m}`!
        let B'' := B0'.erase b_star
        have hB''card : B''.card = m := by rw [Finset.card_erase_of_mem hb_star, hB0'card]; omega
        have hA'B'' : ∀ x ∈ A', ∀ y ∈ B'', B0.Adj (Sum.inl x) (Sum.inr y) := by
          intro x hx y hy
          have hnr := hstarB y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1 x hx
          exact of_not_not ((not_iff_not.mpr (hpart0 x y)).mp hnr)
        exact hnoB0 (complete_K_mm_has_C2m (by omega) B0 A' B'' hA'card (by omega) hA'B'')
  -- Now dispatch whether `B1` is empty or nonempty!
  by_cases hB1 : B1 = ∅
  · refine hcore R B hbipR hbipB hpart hnoR hnoB X1 Y1 hX1 hY1 hcompB ?_
    intro y hy
    by_contra hgt; push Not at hgt
    have hgt' : 2 ≤ (X1'.filter (fun x => B.Adj (Sum.inl x) (Sum.inr y))).card := by
      simpa only [X1', A1, A, Finset.filter_congr_decidable] using Nat.succ_le_of_lt hgt
    have : y ∈ B1 := Finset.mem_filter.mpr ⟨hy, hgt'⟩
    rw [hB1] at this; simp at this
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hB1
    have hy0B' : y0 ∈ B' := (Finset.mem_filter.mp hy0).1
    have hy0nY1 : y0 ∉ Y1 := (Finset.mem_sdiff.mp hy0B').2
    have hy0deg : 2 ≤ (X1'.filter (fun x => B.Adj (Sum.inl x) (Sum.inr y0))).card := (Finset.mem_filter.mp hy0).2
    by_cases hA1 : A1.Nonempty
    · have hdisjA1 : Disjoint A1 X1 := by
        rw [Finset.disjoint_left]; intro x hx hxX1
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 hxX1
      exact hnoB (K_m1_both_sides_attach hm B X1 Y1 hX1 hY1 hcompB A1 hdisjA1
        (fun x hx => (Finset.mem_filter.mp hx).2) hA1 y0 hy0nY1 hy0deg)
    · -- `A1 = ∅` and `B1 ≠ ∅`: swap `(X, Y)`! Then in the swapped graph, `A1_swap = B1 ≠ ∅`, so `B1_swap = ∅`!
      rw [Finset.not_nonempty_iff_eq_empty] at hA1
      obtain ⟨Rs, hbipRs, hadjRs, hcycRs, _⟩ := swap_bip_eq R hbipR
      obtain ⟨Bs, hbipBs, hadjBs, hcycBs, _⟩ := swap_bip_eq B hbipB
      have hpartS : ∀ y x, Rs.Adj (Sum.inl y) (Sum.inr x) ↔ ¬ Bs.Adj (Sum.inl y) (Sum.inr x) := by
        intro y x; rw [hadjRs, hadjBs]; exact hpart x y
      have hcompBs : ∀ y ∈ Y1, ∀ x ∈ X1, Bs.Adj (Sum.inl y) (Sum.inr x) := by
        intro y hy x hx; rw [hadjBs]; exact hcompB x hx y hy
      have hnoRs : ¬ (cycleGraph (2 * m) ⊑ Rs) := fun h => hnoR ((hcycRs (2 * m)).mp h)
      have hnoBs : ¬ (cycleGraph (2 * m) ⊑ Bs) := fun h => hnoB ((hcycBs (2 * m)).mp h)
      refine hcore Rs Bs hbipRs hbipBs hpartS hnoRs hnoBs Y1 X1 hY1 hX1 hcompBs ?_
      intro x hx
      by_contra hgt; push Not at hgt
      -- `y0` is in `A01_swap` (since `A1 = ∅` implies `X1' = X1`)!
      let A01s := (Finset.univ \ Y1).filter (fun y => 2 ≤ (X1.filter (fun u => Bs.Adj (Sum.inl y) (Sum.inr u))).card)
      have hy0_in : y0 ∈ A01s := by
        refine Finset.mem_filter.mpr ⟨hy0B', ?_⟩
        have heq : X1.filter (fun u => Bs.Adj (Sum.inl y0) (Sum.inr u)) =
            X1'.filter (fun u => B.Adj (Sum.inl u) (Sum.inr y0)) := by
          ext u; simp [X1', hA1, hadjBs]
        rw [heq]; exact hy0deg
      have hdisjA01s : Disjoint A01s Y1 := by
        rw [Finset.disjoint_left]; intro y hy hyY1
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 hyY1
      have hgt' : 2 ≤ ((Y1 ∪ A01s).filter (fun y => Bs.Adj (Sum.inl y) (Sum.inr x))).card := by
        simpa only [A01s, Finset.filter_congr_decidable] using Nat.succ_le_of_lt hgt
      exact hnoBs (K_m1_both_sides_attach hm Bs Y1 X1 hY1 hX1 hcompBs A01s hdisjA01s
        (fun y hy => (Finset.mem_filter.mp hy).2) ⟨y0, hy0_in⟩ x (Finset.mem_sdiff.mp hx).2 hgt')

/-! ### Part 3: Disconnected / Cut-vertex / 2-connected split & `c_free_no_K_m1_bound` -/

private lemma exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    IsTwoConn G := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
    · right; right; exact ⟨hconn, h2conn⟩
    · push Not at h2conn
      obtain ⟨c, hc⟩ := h2conn
      have hne_c : Nonempty {u : V // u ≠ c} := by
        have : 1 < (Finset.univ : Finset V).card := by simp; omega
        obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
        by_cases hac : a = c
        · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
        · exact ⟨⟨a, hac⟩⟩
      have : Nonempty ↑{u : V | u ≠ c} := hne_c
      have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
      unfold SimpleGraph.Preconnected at hnotpre
      push Not at hnotpre
      obtain ⟨x0, y0, hxy0⟩ := hnotpre
      let Gc := G.induce {u : V | u ≠ c}
      let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
      let A : Finset V := insert c C
      let B : Finset V := Finset.univ \ C
      have hcnotC : c ∉ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
      have hx0C : x0.val ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
      have hy0notC : y0.val ∉ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨hy, hr⟩; exact hxy0 hr
      have hAB_union : A ∪ B = Finset.univ := by
        ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hAB_inter : A ∩ B = {c} := by
        ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | huC, hunC⟩; exact rfl; exact False.elim (hunC huC)
        · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
      have hA_ge : 2 ≤ A.card := by
        rw [Finset.card_insert_of_notMem hcnotC]
        have : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩; omega
      have hB_ge : 2 ≤ B.card := by
        have hsub : ({c, y0.val} : Finset V) ⊆ B := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rcases hu with rfl | rfl; exact hcnotC; exact hy0notC
        have hne_cy : c ≠ y0.val := y0.2.symm
        calc 2 = ({c, y0.val} : Finset V).card := (Finset.card_pair hne_cy).symm
          _ ≤ B.card := Finset.card_le_card hsub
      have hsum : A.card + B.card = Fintype.card V + 1 := by
        have := Finset.card_union_add_card_inter A B
        rw [hAB_union, hAB_inter, Finset.card_univ, Finset.card_singleton] at this; omega
      right; left
      refine ⟨A, B, c, hAB_union, hAB_inter, hA_ge, by omega, hB_ge, by omega, ?_⟩
      intro x hx y hy hxc hyc hxy
      have hxC : x ∈ C := by
        simp only [A, Finset.mem_insert] at hx; rcases hx with rfl | hx'; exact False.elim (hxc rfl); exact hx'
      have hyNotC : y ∉ C := (Finset.mem_sdiff.mp hy).2
      obtain ⟨_, hrx⟩ := (Finset.mem_filter.mp hxC).2
      have hstep : Gc.Adj ⟨x, hxc⟩ ⟨y, hyc⟩ := hxy
      exact hyNotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hrx.trans hstep.reachable⟩)
  · have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxy0⟩
    have hAB_union : A ∪ B = Finset.univ := by
      ext u; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hAB_inter : A ∩ B = ∅ := Finset.inter_sdiff_self A Finset.univ
    have hA_ge : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
    have hB_ge : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
    have hsum : A.card + B.card = Fintype.card V := by
      have := Finset.card_union_add_card_inter A B
      rw [hAB_union, hAB_inter, Finset.card_univ, Finset.card_empty] at this; omega
    left
    refine ⟨A, B, hAB_union, hAB_inter, hA_ge, by omega, hB_ge, by omega, ?_⟩
    intro x hx y hy hxy
    have hrx : G.Reachable x0 x := (Finset.mem_filter.mp hx).2
    have hny : ¬ G.Reachable x0 y := by
      have := (Finset.mem_sdiff.mp hy).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
    exact hny (hrx.trans hxy.reachable)

private lemma bipEdges_sub_le_gEG {m n : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin n ⊕ Fin n)) (hbip : IsBip G)
    (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (hgEG : ∀ (m a b : ℕ), 5 ≤ m → ∀ H : SimpleGraph (Fin a ⊕ Fin b),
      IsBip H → (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H)) → bipEdges H ≤ gEG m a b)
    (SX SY : Finset (Fin n)) :
    ((SX ×ˢ SY).filter (fun p : Fin n × Fin n => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card ≤
      gEG m SX.card SY.card := by
  let eX := SX.equivFin
  let eY := SY.equivFin
  let H : SimpleGraph (Fin SX.card ⊕ Fin SY.card) :=
    { Adj := fun u v => match u, v with
        | Sum.inl i, Sum.inr j => G.Adj (Sum.inl (eX.symm i).val) (Sum.inr (eY.symm j).val)
        | Sum.inr j, Sum.inl i => G.Adj (Sum.inl (eX.symm i).val) (Sum.inr (eY.symm j).val)
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
      loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
  have hbipH : IsBip H := by intro u v h; cases u <;> cases v <;> simp [H] at h ⊢
  let emb : H ↪g G :=
    { toFun := Sum.elim (fun i => Sum.inl (eX.symm i).val) (fun j => Sum.inr (eY.symm j).val)
      inj' := by
        intro u v huv; cases u <;> cases v <;> simp at huv
        · exact congrArg Sum.inl huv
        · exact congrArg Sum.inr huv
      map_rel_iff' := by
        intro u v; cases u <;> cases v
        · dsimp [H]; simp only [iff_false]; intro h; change G.Adj (Sum.inl _) (Sum.inl _) at h
          rcases hbip _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp at h2
          · simp at h1
        · dsimp [H]; rfl
        · dsimp [H]; exact G.adj_comm _ _
        · dsimp [H]; simp only [iff_false]; intro h; change G.Adj (Sum.inr _) (Sum.inr _) at h
          rcases hbip _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · simp at h2 }
  have hnoH : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H) :=
    fun k hk hc => hno k hk (hc.trans ⟨⟨emb.toHom, emb.injective⟩⟩)
  have hcard : ((SX ×ˢ SY).filter (fun p : Fin n × Fin n => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card = bipEdges H := by
    unfold bipEdges
    apply Finset.card_bij (fun p hp =>
      (eX ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
       eY ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [H]; simp [(Finset.mem_filter.mp hp).2]
    · intro p1 hp1 p2 hp2 heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have h1' := congrArg Subtype.val (eX.injective h1)
      have h2' := congrArg Subtype.val (eY.injective h2)
      exact Prod.ext h1' h2'
    · intro q hq
      refine ⟨((eX.symm q.1).val, (eY.symm q.2).val),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eX.symm q.1).2, (eY.symm q.2).2⟩,
          (Finset.mem_filter.mp hq).2⟩, ?_⟩
      ext <;> simp
  rw [hcard]; exact hgEG m SX.card SY.card hm H hbipH hnoH

private lemma gEG_disc_alg (m a1 b1 a2 b2 : ℕ) (hm : 5 ≤ m)
    (ha : a1 + a2 = 2 * m) (hb : b1 + b2 = 2 * m)
    (h1 : 1 ≤ a1 + b1) (h2 : 1 ≤ a2 + b2)
    (hno1 : ¬ (m - 1 ≤ a1 ∧ m - 1 ≤ b2))
    (hno2 : ¬ (m - 1 ≤ a2 ∧ m - 1 ≤ b1)) :
    gEG m a1 b1 + gEG m a2 b2 ≤ 2 * m ^ 2 - 1 := by
  have hsym : ∀ x1 y1 x2 y2 : ℕ, x1 + x2 = 2 * m → y1 + y2 = 2 * m →
      1 ≤ x1 + y1 → x1 ≤ m - 2 → y1 ≤ m - 2 → gEG m x1 y1 + gEG m x2 y2 ≤ 2 * m ^ 2 - 1 := by
    intro x1 y1 x2 y2 hx hy hpos hx1 hy1
    have h1eq : gEG m x1 y1 = x1 * y1 := by unfold gEG; rw [if_pos (by omega)]
    rw [h1eq]
    by_cases hmin2 : min x2 y2 ≤ 2 * m - 2
    · have h2eq : gEG m x2 y2 = (m - 1) * max x2 y2 + min x2 y2 - (m - 1) := by
        unfold gEG; rw [if_neg (by omega), if_pos hmin2]
      rw [h2eq]
      by_cases hxy : x2 ≤ y2
      · rw [Nat.max_eq_right hxy, Nat.min_eq_left hxy]
        have hmul : x1 * y1 ≤ (m - 2) * y1 := Nat.mul_le_mul_right y1 hx1
        have h1' : (m - 2) * y1 + (m - 1) * y2 = (m - 1) * (2 * m) - y1 := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show y1 ≤ (m - 1) * (2 * m) by calc y1 ≤ 2 * m := by omega
            _ = 1 * (2 * m) := by ring
            _ ≤ (m - 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)] at hy ⊢
          have hmy : (m : ℤ) * (↑y1 + ↑y2) = ↑m * (2 * ↑m) := by rw [hy]
          ring_nf at hmy ⊢; linarith only [hy, hmy]
        have h2' : m - 1 ≤ (m - 1) * y2 + x2 := by
          have : 1 ≤ y2 := by omega
          calc m - 1 = (m - 1) * 1 := by ring
            _ ≤ (m - 1) * y2 := Nat.mul_le_mul_left _ this
            _ ≤ (m - 1) * y2 + x2 := Nat.le_add_right _ _
        have h3' : 1 ≤ 2 * m ^ 2 := by nlinarith
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, h2', h3',
          show y1 ≤ (m - 1) * (2 * m) by calc y1 ≤ 2 * m := by omega
            _ = 1 * (2 * m) := by ring
            _ ≤ (m - 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)] at hmul h1' hx hy hpos hm ⊢
        ring_nf at h1' ⊢; linarith only [hm, hmul, h1', hx, hy, hpos]
      · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
        have hmul : x1 * y1 ≤ (m - 2) * x1 := by rw [mul_comm]; exact Nat.mul_le_mul_right x1 hy1
        have h1' : (m - 2) * x1 + (m - 1) * x2 = (m - 1) * (2 * m) - x1 := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show x1 ≤ (m - 1) * (2 * m) by calc x1 ≤ 2 * m := by omega
            _ = 1 * (2 * m) := by ring
            _ ≤ (m - 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)] at hx ⊢
          have hmx : (m : ℤ) * (↑x1 + ↑x2) = ↑m * (2 * ↑m) := by rw [hx]
          ring_nf at hmx ⊢; linarith only [hx, hmx]
        have h2' : m - 1 ≤ (m - 1) * x2 + y2 := by
          have : 1 ≤ x2 := by omega
          calc m - 1 = (m - 1) * 1 := by ring
            _ ≤ (m - 1) * x2 := Nat.mul_le_mul_left _ this
            _ ≤ (m - 1) * x2 + y2 := Nat.le_add_right _ _
        have h3' : 1 ≤ 2 * m ^ 2 := by nlinarith
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, h2', h3',
          show x1 ≤ (m - 1) * (2 * m) by calc x1 ≤ 2 * m := by omega
            _ = 1 * (2 * m) := by ring
            _ ≤ (m - 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)] at hmul h1' hx hy hpos hm ⊢
        ring_nf at h1' ⊢; linarith only [hm, hmul, h1', hx, hy, hpos]
    · have h2eq : gEG m x2 y2 = (m - 1) * (x2 + y2 - (2 * m - 3)) := by
        unfold gEG; rw [if_neg (by omega), if_neg hmin2]
      rw [h2eq]
      have hx1_le : x1 ≤ 1 := by omega
      have hy1_le : y1 ≤ 1 := by omega
      have hmul : x1 * y1 ≤ 1 := by nlinarith
      have hsum_le : x2 + y2 - (2 * m - 3) ≤ 2 * m + 2 := by omega
      have hprod : (m - 1) * (x2 + y2 - (2 * m - 3)) ≤ (m - 1) * (2 * m + 2) :=
        Nat.mul_le_mul_left _ hsum_le
      have hfin : 1 + (m - 1) * (2 * m + 2) ≤ 2 * m ^ 2 - 1 := by
        zify [show 1 ≤ m by omega, show 1 ≤ 2 * m ^ 2 by nlinarith] at hm ⊢
        ring_nf; linarith only [hm]
      omega
  by_cases ha1 : a1 ≤ m - 2
  · have hb1 : b1 ≤ m - 2 := by omega
    exact hsym a1 b1 a2 b2 ha hb h1 ha1 hb1
  · have hb2 : b2 ≤ m - 2 := by omega
    have ha2 : a2 ≤ m - 2 := by omega
    rw [add_comm]
    exact hsym a2 b2 a1 b1 (by omega) (by omega) h2 ha2 hb2

private lemma gEG_cut_alg (m a1 b1 a2 b2 : ℕ) (hm : 5 ≤ m)
    (ha : a1 + a2 = 2 * m + 1) (hb : b1 + b2 = 2 * m)
    (ha1p : 1 ≤ a1) (ha2p : 1 ≤ a2) (h1 : 2 ≤ a1 + b1) (h2 : 2 ≤ a2 + b2)
    (hno1 : ¬ (m ≤ a1 ∧ m - 1 ≤ b2))
    (hno2 : ¬ (m ≤ a2 ∧ m - 1 ≤ b1)) :
    gEG m a1 b1 + gEG m a2 b2 ≤ 2 * m ^ 2 - 1 := by
  have hsym : ∀ x1 y1 x2 y2 : ℕ, x1 + x2 = 2 * m + 1 → y1 + y2 = 2 * m →
      1 ≤ x1 → 2 ≤ x1 + y1 → x1 ≤ m - 1 → y1 ≤ m - 2 →
      gEG m x1 y1 + gEG m x2 y2 ≤ 2 * m ^ 2 - 1 := by
    intro x1 y1 x2 y2 hx hy hx1p hpos hx1 hy1
    have h1eq : gEG m x1 y1 = x1 * y1 := by unfold gEG; rw [if_pos (by omega)]
    rw [h1eq]
    by_cases hmin2 : min x2 y2 ≤ 2 * m - 2
    · have h2eq : gEG m x2 y2 = (m - 1) * max x2 y2 + min x2 y2 - (m - 1) := by
        unfold gEG; rw [if_neg (by omega), if_pos hmin2]
      rw [h2eq]
      by_cases hxy : x2 ≤ y2
      · rw [Nat.max_eq_right hxy, Nat.min_eq_left hxy]
        have hmul : x1 * y1 ≤ (m - 1) * y1 := Nat.mul_le_mul_right y1 hx1
        have h1' : (m - 1) * y1 + (m - 1) * y2 = (m - 1) * (2 * m) := by rw [← Nat.mul_add, hy]
        have h2' : m - 1 ≤ (m - 1) * y2 + x2 := by
          have : 1 ≤ y2 := by omega
          calc m - 1 = (m - 1) * 1 := by ring
            _ ≤ (m - 1) * y2 := Nat.mul_le_mul_left _ this
            _ ≤ (m - 1) * y2 + x2 := Nat.le_add_right _ _
        have h3' : 1 ≤ 2 * m ^ 2 := by nlinarith
        zify [show 1 ≤ m by omega, h2', h3'] at hmul h1' hx hx1p hm ⊢
        ring_nf at h1' ⊢; linarith only [hm, hmul, h1', hx, hx1p]
      · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
        have hmul : x1 * y1 ≤ (m - 2) * x1 := by rw [mul_comm]; exact Nat.mul_le_mul_right x1 hy1
        have h1' : (m - 2) * x1 + (m - 1) * x2 = (m - 1) * (2 * m + 1) - x1 := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show x1 ≤ (m - 1) * (2 * m + 1) by calc x1 ≤ 2 * m + 1 := by omega
            _ = 1 * (2 * m + 1) := by ring
            _ ≤ (m - 1) * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)] at hx ⊢
          have hmx : (m : ℤ) * (↑x1 + ↑x2) = ↑m * (2 * ↑m + 1) := by rw [hx]
          ring_nf at hmx ⊢; linarith only [hx, hmx]
        have h2' : m - 1 ≤ (m - 1) * x2 + y2 := by
          have : 1 ≤ x2 := by omega
          calc m - 1 = (m - 1) * 1 := by ring
            _ ≤ (m - 1) * x2 := Nat.mul_le_mul_left _ this
            _ ≤ (m - 1) * x2 + y2 := Nat.le_add_right _ _
        have h3' : 1 ≤ 2 * m ^ 2 := by nlinarith
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, h2', h3',
          show x1 ≤ (m - 1) * (2 * m + 1) by calc x1 ≤ 2 * m + 1 := by omega
            _ = 1 * (2 * m + 1) := by ring
            _ ≤ (m - 1) * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)] at hmul h1' hx hy hx1p hpos hm ⊢
        ring_nf at h1' ⊢; linarith only [hm, hmul, h1', hx, hy, hx1p, hpos]
    · have h2eq : gEG m x2 y2 = (m - 1) * (x2 + y2 - (2 * m - 3)) := by
        unfold gEG; rw [if_neg (by omega), if_neg hmin2]
      rw [h2eq]
      have hx1_le : x1 ≤ 2 := by omega
      have hy1_le : y1 ≤ 1 := by omega
      -- Cases: `y1 = 0` (then `x1 = 2, x2 + y2 = 4m - 1`, `0 + (m-1)(2m+2) = 2m^2 - 2`)
      -- or `y1 = 1` (then `x1 <= 2, x2 + y2 <= 4m - 1`, `2 + (m-1)(2m+2) <= 2m^2`? Check `x1 = 1, y1 = 1 -> 1 + (m-1)(2m+2) = 2m^2 - 1`; `x1 = 2, y1 = 1 -> 2 + (m-1)(2m+1) = 2m^2 - m + 1`!)
      by_cases hy0 : y1 = 0
      · have hprod : (m - 1) * (x2 + y2 - (2 * m - 3)) ≤ (m - 1) * (2 * m + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hfin : (m - 1) * (2 * m + 2) ≤ 2 * m ^ 2 - 1 := by
          zify [show 1 ≤ m by omega, show 1 ≤ 2 * m ^ 2 by nlinarith] at hm ⊢
          ring_nf; linarith only [hm]
        rw [hy0, mul_zero, zero_add]; omega
      · by_cases hx1e : x1 = 1
        · have hprod : (m - 1) * (x2 + y2 - (2 * m - 3)) ≤ (m - 1) * (2 * m + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have hfin : 1 + (m - 1) * (2 * m + 2) ≤ 2 * m ^ 2 - 1 := by
            zify [show 1 ≤ m by omega, show 1 ≤ 2 * m ^ 2 by nlinarith] at hm ⊢
            ring_nf; linarith only [hm]
          have hy1e : y1 = 1 := by omega
          have hmul : x1 * y1 = 1 := by rw [hx1e, hy1e]
          omega
        · have hprod : (m - 1) * (x2 + y2 - (2 * m - 3)) ≤ (m - 1) * (2 * m + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hfin : 2 + (m - 1) * (2 * m + 1) ≤ 2 * m ^ 2 - 1 := by
            zify [show 1 ≤ m by omega, show 1 ≤ 2 * m ^ 2 by nlinarith] at hm ⊢
            ring_nf; linarith only [hm]
          have hx1e2 : x1 = 2 := by omega
          have hy1e : y1 = 1 := by omega
          have hmul : x1 * y1 = 2 := by rw [hx1e2, hy1e]
          omega
  by_cases ha1 : a1 ≤ m - 1
  · have hb1 : b1 ≤ m - 2 := by omega
    exact hsym a1 b1 a2 b2 ha hb ha1p h1 ha1 hb1
  · have hb2 : b2 ≤ m - 2 := by omega
    have ha2 : a2 ≤ m - 1 := by omega
    rw [add_comm]
    exact hsym a2 b2 a1 b1 (by omega) (by omega) ha2p h2 ha2 hb2

private lemma c_free_no_empty_K_m1_bound {m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m))) (hbip : IsBip G)
    (hno : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (hno_empty : ¬ ∃ (X1 Y1 : Finset (Fin (2 * m))), X1.card = m - 1 ∧ Y1.card = m - 1 ∧
      ∀ x ∈ X1, ∀ y ∈ Y1, ¬ G.Adj (Sum.inl x) (Sum.inr y))
    (hgEG : ∀ (m a b : ℕ), 5 ≤ m → ∀ H : SimpleGraph (Fin a ⊕ Fin b),
      IsBip H → (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H)) → bipEdges H ≤ gEG m a b)
    (h2c_bnd : ∀ (m : ℕ), 5 ≤ m → ∀ H : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      IsBip H → IsTwoConn H → (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H)) →
      bipEdges H ≤ 2 * m ^ 2 - 1) :
    bipEdges G ≤ 2 * m ^ 2 - 1 := by
  have hcardV : 3 ≤ Fintype.card (Fin (2 * m) ⊕ Fin (2 * m)) := by simp; omega
  rcases exists_split_or_twoConn G hcardV with
    ⟨A, B, hABu, hABi, hAge, _, hBge, _, hnoAB⟩ |
    ⟨A, B, c, hABu, hABi, hAge, _, hBge, _, hnoAB⟩ |
    h2c
  · -- Case 1: Disconnected!
    let AX : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => Sum.inl x ∈ A)
    let AY : Finset (Fin (2 * m)) := Finset.univ.filter (fun y => Sum.inr y ∈ A)
    let BX : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => Sum.inl x ∈ B)
    let BY : Finset (Fin (2 * m)) := Finset.univ.filter (fun y => Sum.inr y ∈ B)
    have hdisjX : Disjoint AX BX := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      have : (Sum.inl x : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hxB).2⟩
      rw [hABi] at this; simp at this
    have hdisjY : Disjoint AY BY := by
      rw [Finset.disjoint_left]; intro y hyA hyB
      have : (Sum.inr y : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hyA).2, (Finset.mem_filter.mp hyB).2⟩
      rw [hABi] at this; simp at this
    have hunX : AX ∪ BX = Finset.univ := by
      ext x; simp only [AX, BX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (Sum.inl x : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∪ B := by rw [hABu]; exact Finset.mem_univ _
      exact iff_true_intro (Finset.mem_union.mp this)
    have hunY : AY ∪ BY = Finset.univ := by
      ext y; simp only [AY, BY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (Sum.inr y : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∪ B := by rw [hABu]; exact Finset.mem_univ _
      exact iff_true_intro (Finset.mem_union.mp this)
    have ha_sum : AX.card + BX.card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisjX, hunX]; simp
    have hb_sum : AY.card + BY.card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisjY, hunY]; simp
    have hAcard : A.card = AX.card + AY.card := by
      have : A = AX.image Sum.inl ∪ AY.image Sum.inr := by
        ext u; cases u with
        | inl x => simp [AX]
        | inr y => simp [AY]
      rw [this, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hBcard : B.card = BX.card + BY.card := by
      have : B = BX.image Sum.inl ∪ BY.image Sum.inr := by
        ext u; cases u with
        | inl x => simp [BX]
        | inr y => simp [BY]
      rw [this, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hno1 : ¬ (m - 1 ≤ AX.card ∧ m - 1 ≤ BY.card) := by
      rintro ⟨h1, h2⟩
      obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h1
      obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h2
      exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy =>
        hnoAB (Sum.inl x) (Finset.mem_filter.mp (hX1s hx)).2 (Sum.inr y) (Finset.mem_filter.mp (hY1s hy)).2⟩
    have hno2 : ¬ (m - 1 ≤ BX.card ∧ m - 1 ≤ AY.card) := by
      rintro ⟨h1, h2⟩
      obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h1
      obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h2
      exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy hadj =>
        hnoAB (Sum.inr y) (Finset.mem_filter.mp (hY1s hy)).2 (Sum.inl x) (Finset.mem_filter.mp (hX1s hx)).2 hadj.symm⟩
    have hed_le : bipEdges G ≤
        ((AX ×ˢ AY).filter (fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card +
        ((BX ×ˢ BY).filter (fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card := by
      unfold bipEdges
      calc (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
          ≤ (((AX ×ˢ AY).filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))) ∪
             ((BX ×ˢ BY).filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2)))).card := by
            apply Finset.card_le_card; intro ⟨x, y⟩ hp
            have hadj := (Finset.mem_filter.mp hp).2
            have hx : x ∈ AX ∨ x ∈ BX := Finset.mem_union.mp (by rw [hunX]; exact Finset.mem_univ x)
            have hy : y ∈ AY ∨ y ∈ BY := Finset.mem_union.mp (by rw [hunY]; exact Finset.mem_univ y)
            rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyA⟩, hadj⟩)
            · exact False.elim (hnoAB _ (Finset.mem_filter.mp hxA).2 _ (Finset.mem_filter.mp hyB).2 hadj)
            · exact False.elim (hnoAB _ (Finset.mem_filter.mp hyA).2 _ (Finset.mem_filter.mp hxB).2 hadj.symm)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyB⟩, hadj⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hb1 := bipEdges_sub_le_gEG hm G hbip hno hgEG AX AY
    have hb2 := bipEdges_sub_le_gEG hm G hbip hno hgEG BX BY
    have halg := gEG_disc_alg m AX.card AY.card BX.card BY.card hm ha_sum hb_sum (by omega) (by omega) hno1 hno2
    omega
  · -- Case 2: Cut-vertex `c`!
    let AX : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => Sum.inl x ∈ A)
    let AY : Finset (Fin (2 * m)) := Finset.univ.filter (fun y => Sum.inr y ∈ A)
    let BX : Finset (Fin (2 * m)) := Finset.univ.filter (fun x => Sum.inl x ∈ B)
    let BY : Finset (Fin (2 * m)) := Finset.univ.filter (fun y => Sum.inr y ∈ B)
    have hAcard : A.card = AX.card + AY.card := by
      have : A = AX.image Sum.inl ∪ AY.image Sum.inr := by
        ext u; cases u with
        | inl x => simp [AX]
        | inr y => simp [AY]
      rw [this, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hBcard : B.card = BX.card + BY.card := by
      have : B = BX.image Sum.inl ∪ BY.image Sum.inr := by
        ext u; cases u with
        | inl x => simp [BX]
        | inr y => simp [BY]
      rw [this, Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hunX : AX ∪ BX = Finset.univ := by
      ext x; simp only [AX, BX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Finset.mem_union.mp (by rw [hABu]; exact Finset.mem_univ _))
    have hunY : AY ∪ BY = Finset.univ := by
      ext y; simp only [AY, BY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Finset.mem_union.mp (by rw [hABu]; exact Finset.mem_univ _))
    have hed_le : bipEdges G ≤
        ((AX ×ˢ AY).filter (fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card +
        ((BX ×ˢ BY).filter (fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2))).card := by
      unfold bipEdges
      calc (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
          ≤ (((AX ×ˢ AY).filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))) ∪
             ((BX ×ˢ BY).filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2)))).card := by
            apply Finset.card_le_card; intro ⟨x, y⟩ hp
            have hadj := (Finset.mem_filter.mp hp).2
            have hx : x ∈ AX ∨ x ∈ BX := Finset.mem_union.mp (by rw [hunX]; exact Finset.mem_univ x)
            have hy : y ∈ AY ∨ y ∈ BY := Finset.mem_union.mp (by rw [hunY]; exact Finset.mem_univ y)
            by_cases hxc : (Sum.inl x : Fin (2 * m) ⊕ Fin (2 * m)) = c
            · have hcinA : Sum.inl x ∈ A := by
                have : c ∈ A ∩ B := by rw [hABi]; simp
                rw [hxc]; exact (Finset.mem_inter.mp this).1
              have hcinB : Sum.inl x ∈ B := by
                have : c ∈ A ∩ B := by rw [hABi]; simp
                rw [hxc]; exact (Finset.mem_inter.mp this).2
              rcases hy with hyA | hyB
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinA⟩, hyA⟩, hadj⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinB⟩, hyB⟩, hadj⟩)
            · by_cases hyc : (Sum.inr y : Fin (2 * m) ⊕ Fin (2 * m)) = c
              · have hcinA : Sum.inr y ∈ A := by
                  have : c ∈ A ∩ B := by rw [hABi]; simp
                  rw [hyc]; exact (Finset.mem_inter.mp this).1
                have hcinB : Sum.inr y ∈ B := by
                  have : c ∈ A ∩ B := by rw [hABi]; simp
                  rw [hyc]; exact (Finset.mem_inter.mp this).2
                rcases hx with hxA | hxB
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinA⟩⟩, hadj⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcinB⟩⟩, hadj⟩)
              · rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyA⟩, hadj⟩)
                · exact False.elim (hnoAB _ (Finset.mem_filter.mp hxA).2 _ (Finset.mem_filter.mp hyB).2 hxc hyc hadj)
                · exact False.elim (hnoAB _ (Finset.mem_filter.mp hyA).2 _ (Finset.mem_filter.mp hxB).2 hyc hxc hadj.symm)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyB⟩, hadj⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hb1 := bipEdges_sub_le_gEG hm G hbip hno hgEG AX AY
    have hb2 := bipEdges_sub_le_gEG hm G hbip hno hgEG BX BY
    cases hc : c with
    | inl xc =>
      have hinterX : AX ∩ BX = {xc} := by
        ext x; simp only [AX, BX, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have : (Sum.inl x : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B ↔ x = xc := by rw [hABi, hc]; simp
        simpa [Finset.mem_inter] using this
      have hdisjY : Disjoint AY BY := by
        rw [Finset.disjoint_left]; intro y hyA hyB
        have : (Sum.inr y : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B :=
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hyA).2, (Finset.mem_filter.mp hyB).2⟩
        rw [hABi, hc] at this; simp at this
      have ha_sum : AX.card + BX.card = 2 * m + 1 := by
        have := Finset.card_union_add_card_inter AX BX
        rw [hunX, hinterX, Finset.card_univ, Finset.card_singleton] at this; simp at this; omega
      have hb_sum : AY.card + BY.card = 2 * m := by
        rw [← Finset.card_union_of_disjoint hdisjY, hunY]; simp
      have hxcAX : xc ∈ AX := (Finset.mem_inter.mp (by rw [hinterX]; simp)).1
      have hxcBX : xc ∈ BX := (Finset.mem_inter.mp (by rw [hinterX]; simp)).2
      have hno1 : ¬ (m ≤ AX.card ∧ m - 1 ≤ BY.card) := by
        rintro ⟨h1, h2⟩
        have h1' : m - 1 ≤ (AX.erase xc).card := by rw [Finset.card_erase_of_mem hxcAX]; omega
        obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h1'
        obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h2
        exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy => by
          have hx' := hX1s hx
          exact hnoAB (Sum.inl x) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).2
            (Sum.inr y) (Finset.mem_filter.mp (hY1s hy)).2
            (by rw [hc]; intro h; exact (Finset.mem_erase.mp hx').1 (Sum.inl.inj h))
            (by rw [hc]; intro h; cases h)⟩
      have hno2 : ¬ (m ≤ BX.card ∧ m - 1 ≤ AY.card) := by
        rintro ⟨h1, h2⟩
        have h1' : m - 1 ≤ (BX.erase xc).card := by rw [Finset.card_erase_of_mem hxcBX]; omega
        obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h1'
        obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h2
        exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy hadj => by
          have hx' := hX1s hx
          exact hnoAB (Sum.inr y) (Finset.mem_filter.mp (hY1s hy)).2
            (Sum.inl x) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx')).2
            (by rw [hc]; intro h; cases h)
            (by rw [hc]; intro h; exact (Finset.mem_erase.mp hx').1 (Sum.inl.inj h)) hadj.symm⟩
      have halg := gEG_cut_alg m AX.card AY.card BX.card BY.card hm ha_sum hb_sum
        (Finset.card_pos.mpr ⟨xc, hxcAX⟩) (Finset.card_pos.mpr ⟨xc, hxcBX⟩)
        (by omega) (by omega) hno1 hno2
      omega
    | inr yc =>
      have hdisjX : Disjoint AX BX := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        have : (Sum.inl x : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B :=
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hxB).2⟩
        rw [hABi, hc] at this; simp at this
      have hinterY : AY ∩ BY = {yc} := by
        ext y; simp only [AY, BY, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have : (Sum.inr y : Fin (2 * m) ⊕ Fin (2 * m)) ∈ A ∩ B ↔ y = yc := by rw [hABi, hc]; simp
        simpa [Finset.mem_inter] using this
      have ha_sum : AX.card + BX.card = 2 * m := by
        rw [← Finset.card_union_of_disjoint hdisjX, hunX]; simp
      have hb_sum : AY.card + BY.card = 2 * m + 1 := by
        have := Finset.card_union_add_card_inter AY BY
        rw [hunY, hinterY, Finset.card_univ, Finset.card_singleton] at this; simp at this; omega
      have hycAY : yc ∈ AY := (Finset.mem_inter.mp (by rw [hinterY]; simp)).1
      have hycBY : yc ∈ BY := (Finset.mem_inter.mp (by rw [hinterY]; simp)).2
      have hno1 : ¬ (m ≤ AY.card ∧ m - 1 ≤ BX.card) := by
        rintro ⟨h1, h2⟩
        have h1' : m - 1 ≤ (AY.erase yc).card := by rw [Finset.card_erase_of_mem hycAY]; omega
        obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h1'
        obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h2
        exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy hadj => by
          have hy' := hY1s hy
          exact hnoAB (Sum.inr y) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).2
            (Sum.inl x) (Finset.mem_filter.mp (hX1s hx)).2
            (by rw [hc]; intro h; exact (Finset.mem_erase.mp hy').1 (Sum.inr.inj h))
            (by rw [hc]; intro h; cases h) hadj.symm⟩
      have hno2 : ¬ (m ≤ BY.card ∧ m - 1 ≤ AX.card) := by
        rintro ⟨h1, h2⟩
        have h1' : m - 1 ≤ (BY.erase yc).card := by rw [Finset.card_erase_of_mem hycBY]; omega
        obtain ⟨Y1, hY1s, hY1c⟩ := Finset.exists_subset_card_eq h1'
        obtain ⟨X1, hX1s, hX1c⟩ := Finset.exists_subset_card_eq h2
        exact hno_empty ⟨X1, Y1, hX1c, hY1c, fun x hx y hy => by
          have hy' := hY1s hy
          exact hnoAB (Sum.inl x) (Finset.mem_filter.mp (hX1s hx)).2
            (Sum.inr y) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy')).2
            (by rw [hc]; intro h; cases h)
            (by rw [hc]; intro h; exact (Finset.mem_erase.mp hy').1 (Sum.inr.inj h))⟩
      have hcomm1 : gEG m AX.card AY.card = gEG m AY.card AX.card := by
        simp only [gEG, min_comm, max_comm, add_comm, mul_comm]
      have hcomm2 : gEG m BX.card BY.card = gEG m BY.card BX.card := by
        simp only [gEG, min_comm, max_comm, add_comm, mul_comm]
      have halg := gEG_cut_alg m AY.card AX.card BY.card BX.card hm hb_sum ha_sum
        (Finset.card_pos.mpr ⟨yc, hycAY⟩) (Finset.card_pos.mpr ⟨yc, hycBY⟩)
        (by omega) (by omega) hno1 hno2
      omega
  · -- Case 3: 2-connected!
    exact h2c_bnd m hm G hbip h2c hno

/-- H1: Bipartite Erdős-Gallai bound `g_EG` (Jackson 1985, Theorem 9) for all `m >= 5`. -/
def H1 : Prop :=
  ∀ m a b : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))

/-- H2: Every 2-connected `C_{>= 2m}`-free bipartite graph on `(2m, 2m)` (`m >= 5`) has at most
`2m^2 - 1` edges. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin (2 * m) ⊕ Fin (2 * m), (G.induce {w | w ≠ v}).Connected) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * m ^ 2 - 1

/-- H3: Every `C_{2m}`-free bipartite graph on `(2m, 2m)` (`m >= 5`) containing some cycle `C_{2c}`
with `c >= m + 1` has at most `2m^2 - 1` edges. -/
def H3 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ G : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∃ c : ℕ, m + 1 ≤ c ∧ cycleGraph (2 * c) ⊑ G) →
      (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * m ^ 2 - 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 m hm R B hcov
  by_contra hnone
  have hnoR : ¬ (cycleGraph (2 * m) ⊑ R) := fun h => hnone (Or.inl h)
  have hnoB : ¬ (cycleGraph (2 * m) ⊑ B) := fun h => hnone (Or.inr h)
  -- Restrict to an edge-disjoint bipartite 2-coloring `(R', B')` of `K_{2m, 2m}` with `R' <= R, B' <= B`!
  let R' : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)) :=
    { Adj := fun u v => match u, v with
        | Sum.inl x, Sum.inr y => R.Adj (Sum.inl x) (Sum.inr y)
        | Sum.inr y, Sum.inl x => R.Adj (Sum.inl x) (Sum.inr y)
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
      loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
  let B' : SimpleGraph (Fin (2 * m) ⊕ Fin (2 * m)) :=
    { Adj := fun u v => match u, v with
        | Sum.inl x, Sum.inr y => ¬ R.Adj (Sum.inl x) (Sum.inr y)
        | Sum.inr y, Sum.inl x => ¬ R.Adj (Sum.inl x) (Sum.inr y)
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simpa using h⟩
      loopless := ⟨fun u h => by cases u <;> simp at h⟩ }
  have hbipR' : IsBip R' := by intro u v h; cases u <;> cases v <;> simp [R'] at h ⊢
  have hbipB' : IsBip B' := by intro u v h; cases u <;> cases v <;> simp [B'] at h ⊢
  have hpart : ∀ x y, R'.Adj (Sum.inl x) (Sum.inr y) ↔ ¬ B'.Adj (Sum.inl x) (Sum.inr y) := by
    intro x y; simp [R', B']
  have hR'sub : ∀ u v, R'.Adj u v → R.Adj u v := by
    intro u v h; cases u <;> cases v <;> simp [R'] at h
    · exact h
    · exact h.symm
  have hB'sub : ∀ u v, B'.Adj u v → B.Adj u v := by
    intro u v h; cases u <;> cases v <;> simp [B'] at h
    · exact (hcov _ _).resolve_left h
    · exact ((hcov _ _).resolve_left h).symm
  have hnoR' : ¬ (cycleGraph (2 * m) ⊑ R') := fun ⟨c⟩ => hnoR ⟨⟨⟨c.toHom, fun h => hR'sub _ _ (c.toHom.map_rel h)⟩, c.injective⟩⟩
  have hnoB' : ¬ (cycleGraph (2 * m) ⊑ B') := fun ⟨c⟩ => hnoB ⟨⟨⟨c.toHom, fun h => hB'sub _ _ (c.toHom.map_rel h)⟩, c.injective⟩⟩
  have hno_empty_R' : ¬ ∃ (X1 Y1 : Finset (Fin (2 * m))), X1.card = m - 1 ∧ Y1.card = m - 1 ∧
      ∀ x ∈ X1, ∀ y ∈ Y1, ¬ R'.Adj (Sum.inl x) (Sum.inr y) := by
    rintro ⟨X1, Y1, hX1, hY1, hne⟩
    exact no_mono_K_m1 hm R' B' hbipR' hbipB' hpart hnoR' hnoB' X1 Y1 hX1 hY1
      (fun x hx y hy => of_not_not ((not_iff_not.mpr (hpart x y)).mp (hne x hx y hy)))
  have hno_empty_B' : ¬ ∃ (X1 Y1 : Finset (Fin (2 * m))), X1.card = m - 1 ∧ Y1.card = m - 1 ∧
      ∀ x ∈ X1, ∀ y ∈ Y1, ¬ B'.Adj (Sum.inl x) (Sum.inr y) := by
    rintro ⟨X1, Y1, hX1, hY1, hne⟩
    have hpart' : ∀ x y, B'.Adj (Sum.inl x) (Sum.inr y) ↔ ¬ R'.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y; rw [hpart]; simp
    exact no_mono_K_m1 hm B' R' hbipB' hbipR' hpart' hnoB' hnoR' X1 Y1 hX1 hY1
      (fun x hx y hy => of_not_not ((not_iff_not.mpr (hpart' x y)).mp (hne x hx y hy)))
  have hR'bnd : bipEdges R' ≤ 2 * m ^ 2 - 1 := by
    by_cases hlong : ∃ c : ℕ, m + 1 ≤ c ∧ cycleGraph (2 * c) ⊑ R'
    · exact hH3 m hm R' hbipR' hnoR' hlong
    · have hno_ge : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R') := by
        intro k hk hc
        by_cases hkm : k = m
        · rw [hkm] at hc; exact hnoR' hc
        · exact hlong ⟨k, by omega, hc⟩
      exact c_free_no_empty_K_m1_bound hm R' hbipR' hno_ge hno_empty_R' hH1 hH2
  have hB'bnd : bipEdges B' ≤ 2 * m ^ 2 - 1 := by
    by_cases hlong : ∃ c : ℕ, m + 1 ≤ c ∧ cycleGraph (2 * c) ⊑ B'
    · exact hH3 m hm B' hbipB' hnoB' hlong
    · have hno_ge : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ B') := by
        intro k hk hc
        by_cases hkm : k = m
        · rw [hkm] at hc; exact hnoB' hc
        · exact hlong ⟨k, by omega, hc⟩
      exact c_free_no_empty_K_m1_bound hm B' hbipB' hno_ge hno_empty_B' hH1 hH2
  have hsum : bipEdges R' + bipEdges B' = 4 * m ^ 2 := by
    unfold bipEdges
    have hB1 : ∀ (dB : DecidablePred (fun p : Fin (2 * m) × Fin (2 * m) => B'.Adj (Sum.inl p.1) (Sum.inr p.2)))
        (dR : DecidablePred (fun p : Fin (2 * m) × Fin (2 * m) => ¬ R'.Adj (Sum.inl p.1) (Sum.inr p.2))),
        (@Finset.filter _ _ dB Finset.univ).card = (@Finset.filter _ _ dR Finset.univ).card := by
      intro dB dR
      apply Finset.card_bij (fun p _ => p)
      · intro p hp; simp [R', B'] at hp ⊢; exact hp
      · intro a _ b _ h; exact h
      · intro p hp; refine ⟨p, ?_, rfl⟩; simp [R', B'] at hp ⊢; exact hp
    rw [hB1 _ (fun p => instDecidableNot)]
    rw [Finset.card_filter_add_card_filter_not (fun p : Fin (2 * m) × Fin (2 * m) => R'.Adj (Sum.inl p.1) (Sum.inr p.2))]
    simp; ring
  have hm2 : 1 ≤ 2 * m ^ 2 := by nlinarith
  omega

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H1_R1
