import FormalConjectures.ErdosProblems.«1032»

namespace OMA.E1032
open SimpleGraph Filter

abbrev C := Fin 3

structure Palette (X I J : Type) where
  base : SimpleGraph X
  group : I → J → X
  hits : ∀ c : base.Coloring C, ∃ i, Function.Surjective fun j => c (group i j)
  focus : ∀ i j, ∃ c : base.Coloring C, c (group i j) = 0 ∧
    (∀ l, l ≠ j → c (group i l) ≠ 0) ∧ ∀ k, k ≠ i → ∃ a, ∀ l, c (group k l) ≠ a

abbrev V (X I J : Type) := (X ⊕ (I × I × J)) ⊕ (X ⊕ (I × I × J))
variable {X I J : Type} (P : Palette X I J)

abbrev left (x : X) : V X I J := .inl (.inl x)
abbrev right (x : X) : V X I J := .inr (.inl x)
abbrev L (i k : I) (j : J) : V X I J := .inl (.inr (i, k, j))
abbrev R (i k : I) (l : J) : V X I J := .inr (.inr (i, k, l))

inductive Arrow (b : Bool) : V X I J → V X I J → Prop
  | baseL {x y} : b = true → P.base.Adj x y → Arrow b (left x) (left y)
  | baseR {x y} : b = true → P.base.Adj x y → Arrow b (right x) (right y)
  | matchL (i k j) : Arrow b (left (P.group i j)) (L i k j)
  | matchR (i k l) : Arrow b (right (P.group k l)) (R i k l)
  | cross (i k j l) : Arrow b (L i k j) (R i k l)

def graph (b : Bool) : SimpleGraph (V X I J) := fromRel (Arrow P b)

lemma arrow_adj {b x y} (h : Arrow P b x y) : (graph P b).Adj x y := ⟨by
  cases h with
  | baseL _ h => exact fun he => h.ne (Sum.inl.inj (Sum.inl.inj he))
  | baseR _ h => exact fun he => h.ne (Sum.inl.inj (Sum.inr.inj he))
  | _ => simp, Or.inl h⟩

lemma not_colorable : ¬ (graph P true).Colorable 3 := by
  classical
  rintro ⟨c⟩
  obtain ⟨i, hi⟩ := P.hits (Coloring.mk (fun x => c (left x)) fun h => c.valid (arrow_adj P (.baseL rfl h)))
  obtain ⟨k, hk⟩ := P.hits (Coloring.mk (fun x => c (right x)) fun h => c.valid (arrow_adj P (.baseR rfl h)))
  have hmiss : (∃ a, ∀ j, c (L i k j) = a) ∨ (∃ a, ∀ l, c (R i k l) = a) := by
    by_contra! hn
    obtain ⟨j0, hj0⟩ := hn.1 0; obtain ⟨j1, hj1⟩ := hn.1 (c (L i k j0))
    obtain ⟨l0, hl0⟩ := hn.2 0; obtain ⟨l1, hl1⟩ := hn.2 (c (R i k l0))
    exact (by decide : ∀ a b c d : C, b ≠ a → d ≠ c → a ≠ c → a ≠ d → b ≠ c → b ≠ d → False) _ _ _ _ hj1 hl1
      (c.valid (arrow_adj P (.cross i k j0 l0))) (c.valid (arrow_adj P (.cross i k j0 l1)))
      (c.valid (arrow_adj P (.cross i k j1 l0))) (c.valid (arrow_adj P (.cross i k j1 l1)))
  rcases hmiss with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨j, hj⟩ := hi a; exact c.valid (arrow_adj P (.matchL i k j)) (hj.trans (ha j).symm)
  · obtain ⟨l, hl⟩ := hk a; exact c.valid (arrow_adj P (.matchR i k l)) (hl.trans (ha l).symm)

lemma exists_other (a b : C) : ∃ c : C, c ≠ a ∧ c ≠ b := by fin_cases a <;> fin_cases b <;> decide

def cutEdge (i k : I) (j l : J) (d : C) : Sym2 (V X I J) :=
  if d = 0 then s(L i k j, R i k l) else if d = 1 then s(left (P.group i j), L i k j) else s(right (P.group k l), R i k l)

lemma cut_colorable (i k : I) (j l : J) (d : C) : ((graph P true).deleteEdges {cutEdge P i k j l d}).Colorable 3 := by
  classical
  obtain ⟨f, hf, hf', hfo⟩ := P.focus i j
  obtain ⟨g₀, hg₀, hg₀', hgo₀⟩ := P.focus k l
  let σ : C ≃ C := Equiv.swap 0 1
  let g : P.base.Coloring C := Coloring.mk (σ ∘ g₀) fun h he => g₀.valid h (σ.injective he)
  have hg : g (P.group k l) = 1 := by change σ (g₀ _) = _; simp [hg₀, σ]
  have hg' (t : J) (ht : t ≠ l) : g (P.group k t) ≠ 1 := fun h => by
    change σ (g₀ (P.group k t)) = 1 at h
    exact hg₀' t ht (σ.injective (show σ (g₀ _) = σ 0 by simpa [σ] using h))
  let e := cutEdge P i k j l d
  have extend (a b : I) : ∃ p q : J → C,
      (∀ t, f (P.group a t) = p t → s(left (P.group a t), L a b t) = e) ∧
      (∀ t, g (P.group b t) = q t → s(right (P.group b t), R a b t) = e) ∧
      ∀ t u, p t = q u → s(L a b t, R a b u) = e := by
    by_cases hb : a = i ∧ b = k
    · obtain ⟨rfl, rfl⟩ := hb
      refine ⟨fun t => if t = j ∧ d ≠ 1 then 2 else 0, fun t => if t = l ∧ d ≠ 2 then 2 else 1, ?_, ?_, ?_⟩
      · intro t eq; by_cases h : t = j
        · subst t; fin_cases d <;> simp_all [e, cutEdge]
        · exact (hf' t h (by simpa [h] using eq)).elim
      · intro t eq; by_cases h : t = l
        · subst t; fin_cases d <;> simp_all [e, cutEdge]
        · exact (hg' t h (by simpa [h] using eq)).elim
      · intro u v eq; by_cases hu : u = j <;> by_cases hv : v = l <;> fin_cases d <;> simp_all [e, cutEdge]
    · have none : (∃ z, ∀ t, f (P.group a t) ≠ z) ∨ (∃ z, ∀ t, g (P.group b t) ≠ z) := by
        by_cases ha : a = i
        · obtain ⟨z, hz⟩ := hgo₀ b fun h => hb ⟨ha, h⟩; exact Or.inr ⟨σ z, fun t h => hz t (σ.injective h)⟩
        · exact Or.inl (hfo a ha)
      rcases none with ⟨z, hz⟩ | ⟨z, hz⟩
      · choose q hq using fun t => exists_other (g (P.group b t)) z
        exact ⟨fun _ => z, q, fun t h => (hz t h).elim, fun t h => ((hq t).1.symm h).elim, fun _ u h => ((hq u).2.symm h).elim⟩
      · choose p hp using fun t => exists_other (f (P.group a t)) z
        exact ⟨p, fun _ => z, fun t h => ((hp t).1.symm h).elim, fun t h => (hz t h).elim, fun t _ h => ((hp t).2 h).elim⟩
  choose p q hpq using extend
  let c : V X I J → C
    | .inl (.inl x) => f x | .inr (.inl x) => g x | .inl (.inr (a, b, t)) => p a b t | .inr (.inr (a, b, t)) => q a b t
  have single {x y} (h : Arrow P true x y) (hc : c x = c y) : s(x, y) = e := by
    cases h with
    | baseL _ h => exact (f.valid h hc).elim | baseR _ h => exact (g.valid h hc).elim
    | matchL a b t => exact (hpq a b).1 t hc | matchR a b t => exact (hpq a b).2.1 t hc | cross a b t u => exact (hpq a b).2.2 t u hc
  refine ⟨Coloring.mk c fun {x y} h hc => ?_⟩
  obtain ⟨ha, he⟩ := deleteEdges_adj.mp h
  rcases ha.2 with h | h
  · exact he (single h hc)
  · exact he (Sym2.eq_swap.trans (single h hc.symm))

abbrev size (t : ℕ) := 2 * t + 3
abbrev A (t : ℕ) := Fin (size t)
abbrev Pt (t : ℕ) := A t × A t

def rotate {t} (i : A t) : A t := if h : i.val + 1 < size t then ⟨i.val + 1, h⟩ else 0

lemma rotate_step {t} (i : A t) : (rotate i).val = i.val + 1 ∨ (i.val + 1 = size t ∧ (rotate i).val = 0) := by
  have := i.isLt; unfold rotate; split <;> simp_all [size]; omega

def baseStep {t} (x y : Pt t) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨ (x.2.val + 1 = size t ∧ y.2.val = 0 ∧ y.1 = rotate x.1)

def baseCycle (t : ℕ) := fromRel (@baseStep t)

def mkColor {t} (f : Pt t → C) (h : ∀ x y, baseStep x y → f x ≠ f y) : (baseCycle t).Coloring C :=
  Coloring.mk f fun a => a.2.elim (h _ _) fun e => (h _ _ e).symm

def atGroup {t} : Option (A t) → A t → Pt t | none, i => (i, 0) | some i, j => (i, j)

def spike (r x : ℕ) : C := if x = r then 0 else if (x + (if x < r then 0 else 1)) % 2 = 0 then 1 else 2

lemma spike_zero (r x : ℕ) : spike r x = 0 ↔ x = r := by unfold spike; split_ifs <;> simp_all

lemma spike_step {N r x y : ℕ} (odd : N % 2 = 1) (rN : r < N) (_xN : x < N) (_yN : y < N)
    (hN : 1 < N) (step : y = x + 1 ∨ (x + 1 = N ∧ y = 0)) : spike r x ≠ spike r y := by
  unfold spike; split_ifs <;> first | decide | omega

def palette (t : ℕ) : Palette (Pt t) (Option (A t)) (A t) where
  base := baseCycle t
  group := atGroup
  hits c := by
    classical
    have sadj : ∀ {x y : Pt t}, baseStep x y → (baseCycle t).Adj x y := fun h => ⟨by
      rintro rfl; rcases h with ⟨_, hy⟩ | ⟨he, hz, _⟩ <;> unfold size at * <;> omega, Or.inl h⟩
    have even_path (g : A t → C) (z : C) (hz : ∀ j, g j ≠ z) (hs : ∀ a b : A t, a.val + 1 = b.val → g a ≠ g b) :
        ∀ (k : ℕ) (hk : 2 * k < size t), g ⟨2 * k, hk⟩ = g 0 := fun k => by
      have rule : ∀ a b d o : C, a ≠ b → b ≠ d → a ≠ o → b ≠ o → d ≠ o → a = d := by decide
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (rule (g ⟨2 * (k + 1), hk⟩) (g ⟨2 * k + 1, by omega⟩) (g ⟨2 * k, by omega⟩) z
          (hs _ _ (by dsimp; omega)).symm (hs _ _ rfl).symm (hz _) (hz _) (hz _)).trans (ih (by omega))
    by_contra! contra
    have miss (i : Option (A t)) : ∃ z, ∀ j, c (atGroup i j) ≠ z := by simpa [Function.Surjective] using contra i
    let last : A t := ⟨2 * (t + 1), by unfold size; omega⟩
    have last_eq (i : A t) : c (i, last) = c (i, 0) :=
      let ⟨z, hz⟩ := miss (some i)
      even_path (fun a => c (i, a)) z hz (fun a b h => c.valid (sadj (Or.inl ⟨rfl, h⟩))) (t + 1) last.isLt
    have wrap (i : A t) : c (i, 0) ≠ c (rotate i, 0) := by
      rw [← last_eq i]; exact c.valid (sadj (Or.inr ⟨by simp [last, size]; omega, rfl, rfl⟩))
    obtain ⟨z, hz⟩ := miss none
    have heq := even_path (fun i => c (i, 0)) z hz (fun a b h => by
      have : rotate a = b := Fin.ext (by have := b.isLt; simp [rotate, h])
      exact this ▸ wrap a) (t + 1) last.isLt
    have zero : rotate last = 0 := by simp [rotate, last, size]; omega
    exact wrap last (by rw [zero]; exact heq)
  focus := by
    rintro (_ | i) j
    · let b (a : A t) := spike j.val a.val
      let other (a : C) : C := if a = 0 then 1 else 0
      have ne (a : C) : other a ≠ a := by unfold other; split <;> grind
      let f (x : Pt t) := if x.2.val % 2 = 0 then b x.1 else other (b x.1)
      have proper {x y : Pt t} (h : baseStep x y) : f x ≠ f y := by
        rcases h with ⟨hi, hj⟩ | ⟨hj, hz, hi⟩
        · simp only [f, hi, ← hj]; split_ifs <;> first | exact ne _ | exact (ne _).symm | omega
        · have hpar : x.2.val % 2 = 0 := by unfold size at hj; omega
          simp only [f, hpar, hz, Nat.zero_mod, if_true, hi]
          exact spike_step (N := size t) (by simp [size, Nat.add_mod]) j.isLt x.1.isLt (rotate x.1).isLt (by unfold size; omega) (rotate_step x.1)
      refine ⟨mkColor f (fun _ _ => proper), (spike_zero _ _).mpr rfl, fun l hl h => hl (Fin.ext ((spike_zero _ _).mp h)), ?_⟩
      rintro (_ | i) hk; · exact (hk rfl).elim
      obtain ⟨z, h₁, h₂⟩ := exists_other (b i) (other (b i))
      exact ⟨z, fun l => by change (if l.val % 2 = 0 then b i else other (b i)) ≠ z; split <;> first | exact h₁.symm | exact h₂.symm⟩
    · by_cases hj : j = 0
      · subst j
        let off (a : A t) : ℕ := if i.val ≤ a.val then a.val - i.val else size t + a.val - i.val
        let fs (a b : ℕ) : C := if a = 0 then if b = 0 then 0 else if b % 2 = 0 then 1 else 2 else if b % 2 = 1 then 2 else if a % 2 = 1 then 0 else 1
        have proper {x y : Pt t} (h : baseStep x y) : fs (off x.1) x.2.val ≠ fs (off y.1) y.2.val := by
          have hs : ∀ {u v : ℕ}, (u = off x.1 ∧ v = x.2.val + 1) ∨ (v = 0 ∧ x.2.val + 1 = size t ∧ (u = off x.1 + 1 ∨ (off x.1 + 1 = size t ∧ u = 0))) →
              fs (off x.1) x.2.val ≠ fs u v := fun h' => by
            have : size t % 2 = 1 := by simp [size, Nat.add_mod]
            have : 2 < size t := by unfold size; omega
            have := x.2.isLt
            obtain ⟨rfl, rfl⟩ | ⟨rfl, hl, (rfl | ⟨he, rfl⟩)⟩ := h' <;> dsimp [fs] <;> split_ifs <;> first | contradiction | decide | omega
          refine hs ?_
          rcases h with ⟨hi, hj⟩ | ⟨hj, hz, hi⟩
          · exact Or.inl ⟨by rw [hi], hj.symm⟩
          · refine Or.inr ⟨hz, hj, ?_⟩
            rw [hi]; have := i.isLt; have := x.1.isLt; have := (rotate x.1).isLt
            rcases rotate_step x.1 with hr | ⟨hr, h0⟩ <;> dsimp [off] <;> split_ifs <;> omega
        refine ⟨mkColor (fun x => fs (off x.1) x.2.val) (fun _ _ => proper), by change fs (off i) 0 = 0; simp [fs, off],
          fun l hl => by have h : l.val ≠ 0 := fun he => hl (Fin.ext he); change fs (off i) l.val ≠ 0; simp [fs, off, h]; split <;> decide, fun k hk => ?_⟩
        cases k with
        | none => exact ⟨2, fun l => by change fs (off l) 0 ≠ 2; simp only [fs, Nat.zero_mod, if_true]; split_ifs <;> first | contradiction | decide⟩
        | some a =>
          have hn : off a ≠ 0 := fun he => hk (congrArg some (Fin.ext (by have := i.isLt; have := a.isLt; dsimp [off] at he; split_ifs at he <;> omega)))
          exact ⟨if off a % 2 = 1 then 1 else 0, fun l => by change fs (off a) l.val ≠ _; dsimp [fs]; split_ifs <;> first | contradiction | decide⟩
      · let pos (x : Pt t) := x.1.val * size t + x.2.val
        have pos_lt (x : Pt t) : pos x < size t * size t := by
          have := Nat.mul_le_mul_right (size t) (Nat.succ_le_of_lt x.1.isLt); rw [Nat.succ_mul] at this; have := x.2.isLt; dsimp [pos]; omega
        have pos_inj : Function.Injective pos := fun x y eq => by
          have hx := x.2.isLt; have hy := y.2.isLt
          refine Prod.ext (Fin.ext (by_contra fun h => ?_)) (Fin.ext (by simpa [pos, Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using congrArg (· % size t) eq))
          have ne {a b : Pt t} (ha : a.1.val < b.1.val) : pos a < pos b := by
            have := Nat.mul_le_mul_right (size t) ha; rw [Nat.succ_mul] at this; have := a.2.isLt; dsimp [pos]; omega
          rcases lt_or_gt_of_ne h with h | h; exact (ne h).ne eq; exact (ne h).ne eq.symm
        have proper {x y : Pt t} (h : baseStep x y) : spike (pos (i, j)) (pos x) ≠ spike (pos (i, j)) (pos y) := by
          refine spike_step (N := size t * size t) (by simp [size, Nat.mul_mod, Nat.add_mod]) (pos_lt _) (pos_lt _) (pos_lt _) (by unfold size; nlinarith) ?_
          rcases h with ⟨hi, hj⟩ | ⟨hj, hz, hi⟩
          · left; dsimp [pos]; rw [hi, ← hj]; omega
          · rcases rotate_step x.1 with hr | ⟨hr, h0⟩
            · left; simp only [pos, hz, hi, hr, Nat.succ_mul]; omega
            · right; simp only [pos, hi, h0, hz, zero_mul, add_zero, and_true]
              calc x.1.val * size t + x.2.val + 1 = (x.1.val + 1) * size t := by rw [Nat.succ_mul]; omega
                _ = _ := by rw [hr]
        have only {x : Pt t} (h : spike (pos (i, j)) (pos x) = 0) : x = (i, j) := pos_inj ((spike_zero _ _).mp h)
        refine ⟨mkColor (fun x => spike (pos (i, j)) (pos x)) (fun _ _ => proper), (spike_zero _ _).mpr rfl,
          fun l hl h => hl (congrArg Prod.snd (only h)), fun k hk => ⟨0, fun l he => ?_⟩⟩
        have eq := only (x := atGroup k l) he
        cases k with | none => exact hj (congrArg Prod.snd eq).symm | some a => exact hk (congrArg some (congrArg Prod.fst eq))

open scoped Classical in
theorem main : type_of% @Erdos1032.erdos_1032.variants.simonovits_toft := by
  refine ⟨1 / 3, by norm_num, frequently_atTop.mpr fun t => ?_⟩
  let m := size t; let n := 2 * m ^ 2 + 2 * (m + 1) ^ 2 * m
  let T := V (Pt t) (Option (A t)) (A t)
  have card : Fintype.card T = n := by
    simp only [T, V, Pt, A, n, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; dsimp [m]; ring
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq card).symm
  let G := (graph (palette t) true).comap e
  let F := (graph (palette t) false).comap e
  let : Nonempty (Fin n) := ⟨e.symm (left ((0, 0) : Pt t))⟩
  have hFG : F ≤ G := by
    have aux : ∀ {x y}, Arrow (palette t) false x y → Arrow (palette t) true x y := fun h => by
      cases h with | baseL h => cases h | baseR h => cases h | _ => constructor
    exact fun _ _ h => ⟨h.1, h.2.imp aux aux⟩
  have hG : ¬ G.Colorable 3 := fun hc => not_colorable (palette t) (hc.of_hom (Iso.comap e _).symm.toHom)
  have hdeg' : ∀ w : T, m ≤ (graph (palette t) false).degree w := fun w => by
    rw [← card_neighborSet_eq_degree, ← Fintype.card_fin m]
    have hIJ : Fintype.card (A t) ≤ Fintype.card (Option (A t)) := by simp
    have hcv : ∀ x : Pt t, ∃ i j, (palette t).group i j = x := fun x => ⟨some x.1, x.2, rfl⟩
    rcases w with (x | ⟨i, k, j⟩) | (x | ⟨i, k, l⟩)
    · obtain ⟨i, j, rfl⟩ := hcv x
      exact hIJ.trans (Fintype.card_le_of_injective (fun k => ⟨L i k j, arrow_adj _ (.matchL i k j)⟩)
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h)))).2).1)
    · exact Fintype.card_le_of_injective (fun l => ⟨R i k l, arrow_adj _ (.cross i k j l)⟩)
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))).2).2
    · obtain ⟨k, l, rfl⟩ := hcv x
      exact hIJ.trans (Fintype.card_le_of_injective (fun i => ⟨R i k l, arrow_adj _ (.matchR i k l)⟩)
        fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))).1)
    · exact Fintype.card_le_of_injective (fun j => ⟨L i k j, (arrow_adj _ (.cross i k j l)).symm⟩)
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h)))).2).2
  have hdeg (v : Fin n) : m ≤ F.degree v := by
    rw [← (Iso.comap e (graph (palette t) false)).degree_eq v]; exact hdeg' (e v)
  have heF : ∀ ed ∈ F.edgeSet, (G.deleteEdges {ed}).Colorable 3 := Sym2.ind fun u v huv => by
    have del {x y} (h : Arrow (palette t) false x y) : ((graph (palette t) true).deleteEdges {s(x, y)}).Colorable 3 := by
      cases h with
      | baseL h => cases h | baseR h => cases h
      | matchL a b s => exact cut_colorable _ a b s 0 1
      | matchR a b s => exact cut_colorable _ a b 0 s 2
      | cross a b s r => exact cut_colorable _ a b s r 0
    have hc' : ((graph (palette t) true).deleteEdges {s(e u, e v)}).Colorable 3 := by
      rcases (show (graph (palette t) false).Adj (e u) (e v) from huv).2 with h | h
      · exact del h
      · rw [Sym2.eq_swap]; exact del h
    obtain ⟨c⟩ := hc'
    refine ⟨Coloring.mk (fun x => c (e x)) fun {a b} hab => c.valid (deleteEdges_adj.mpr ⟨hab.1, fun he => (deleteEdges_adj.mp hab).2 ?_⟩)⟩
    change s(e a, e b) = s(e u, e v) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Sym2.eq_iff.mpr (.inl ⟨e.injective h.1, e.injective h.2⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨e.injective h.1, e.injective h.2⟩)
  obtain ⟨H, hHG, hnH, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun K : SimpleGraph (Fin n) => ¬ K.Colorable 3) G hG
  have hFH : F ≤ H := fun a b hab => by_contra fun h => hnH <| (heF s(a, b) hab).mono_left fun x y hxy =>
    deleteEdges_adj.mpr ⟨hHG hxy, fun hmem => by
      change s(x, y) = s(a, b) at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h hxy; exact h hxy.symm⟩
  have hdel : ∀ ed ∈ H.edgeSet, (H.deleteEdges {ed}).Colorable 3 := fun ed hed => by_contra fun hn' =>
    Set.disjoint_left.mp (deleteEdges_eq_self.mp (le_antisymm (H.deleteEdges_le {ed}) (hmin hn' (H.deleteEdges_le {ed})))) hed (Set.mem_singleton ed)
  have nbr (v : Fin n) : ∃ w, H.Adj v w :=
    let ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le (by dsimp [m, size]; omega) (hdeg v)); ⟨w, hFH hw⟩
  have chrom : H.chromaticNumber = 4 := (chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).mpr ⟨by
    let v : Fin n := Classical.arbitrary _; obtain ⟨w, hvw⟩ := nbr v; obtain ⟨c⟩ := hdel s(v, w) hvw
    refine ⟨Coloring.mk (fun x => if x = v then Fin.last 3 else (c x).castSucc) fun {x y} hxy => ?_⟩
    by_cases hx : x = v
    · have hy : y ≠ v := by grind [Adj.ne]
      simpa only [if_pos hx, if_neg hy] using (Fin.castSucc_ne_last (c y)).symm
    by_cases hy : y = v
    · simpa only [if_neg hx, if_pos hy] using Fin.castSucc_ne_last (c x)
    simpa [hx, hy] using c.valid (deleteEdges_adj.mpr ⟨hxy, by simp [hx, hy]⟩), hnH⟩
  have hcrit : Erdos1032.IsKCritical H 4 := ⟨⟨chrom, fun v => by
    obtain ⟨w, hvw⟩ := nbr v; obtain ⟨c⟩ := hdel s(v, w) hvw
    let K := (⊤ : H.Subgraph).deleteVerts {v}
    have hc : K.coe.Colorable 3 := ⟨Coloring.mk (fun x => c x.val) fun {x y} hxy => by
      have hx : (x : Fin n) ≠ v := x.property.2; have hy : (y : Fin n) ≠ v := y.property.2
      exact c.valid (deleteEdges_adj.mpr ⟨K.adj_sub hxy, by simp [hx, hy]⟩)⟩
    exact lt_of_le_of_lt hc.chromaticNumber_le (lt_of_lt_of_le (by rw [chrom]; decide)
      (chromaticNumber_mono_of_hom (Subgraph.topIso (G := H)).symm.toHom))⟩,
    fun ed hed => lt_of_le_of_lt (hdel ed hed).chromaticNumber_le (by rw [chrom]; decide)⟩
  have hmH : m ≤ H.minDegree := H.le_minDegree_of_forall_le_degree m fun v => (hdeg v).trans (F.degree_le_of_le hFH)
  have hm1 : 1 ≤ m := by dsimp [m, size]; omega
  refine ⟨n, (by dsimp [m, size]; omega : t ≤ m).trans (by dsimp [n]; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]), H, hcrit, ?_⟩
  have hr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hb : (n : ℝ) ≤ (3 * (m : ℝ)) ^ 3 := by
    dsimp [n]; push_cast
    nlinarith [sq_nonneg (m : ℝ), mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (m : ℝ)), mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ (m : ℝ))]
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)) hb (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hroot; norm_num at hroot
  have hdeg' : (m : ℝ) ≤ H.minDegree := by exact_mod_cast hmH
  linarith

end OMA.E1032

theorem OMA.solution : type_of% @Erdos1032.erdos_1032.variants.simonovits_toft := OMA.E1032.main
