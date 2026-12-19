import OMAStatements.S_mo_463658
/-!
Assembled self-contained proof of `mo-463658` under Apache-2.0.
Credits:
- Reduction `mo-463658.R1` and leaf `H1`: @RGerhardt-Pressmind (upstream/main)
- Leaf `H2`: @Inous2018 (upstream/main)
- Leaf `H3`: @Cameron-Lyons (PR #213661)
-/
namespace OMA.R_mo_463658_R1
open OMA.S_mo_463658
def H1 : Prop := ∀ w r, countEvent (@crossing w r) ≤ (2^(2*r+2)-1)^w
def H2 : Prop := ∀ w r (a : CellColouring w r), ¬ crossing a → arm a
def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ w r : ℕ, (countEvent (@arm w r) : ℝ) ≤
  (Fintype.card (CellColouring w r) : ℝ) * (C * w * Real.exp (-(r:ℝ)/C))
private theorem count_mono {w r : ℕ} (P Q : CellColouring w r → Prop)
    (imp : ∀ a, P a → Q a) : countEvent P ≤ countEvent Q := by
  classical
  unfold countEvent
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact imp a ha
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_463658.main := by
  classical
  intro h₁ h₂ h₃
  obtain ⟨C,hC,h⟩ := h₃
  refine ⟨h₁,C,hC,?_⟩
  intro w r
  apply le_trans _ (h w r)
  have hn := count_mono (fun a : CellColouring w r => ¬ crossing a) arm (h₂ w r)
  exact_mod_cast hn
end OMA.R_mo_463658_R1
namespace OMA.P_mo_463658_R1_H1
open OMA.S_mo_463658 OMA.R_mo_463658_R1
private theorem monochrome_column_blocks {w r : ℕ} (a : CellColouring w r) (i : Fin w)
    (hi : a i = fun _ => true) : ¬ crossing a := by
  intro path
  have col (y : ℕ) (hy : y < 2*r+2) : colour a (i.val+1) y = true := by
    have h : 0 < i.val+1 ∧ i.val+1 ≤ w := by omega
    simpa [colour, h, hy] using congrFun hi (⟨y,hy⟩ : Fin (2*r+2))
  have keep (u v : Vertex)
      (e : positiveEdge a u v ∨ positiveEdge a v u) (hu : u.1 ≤ i.val+1) :
      v.1 ≤ i.val+1 := by
    by_contra hv
    rcases e with (⟨eqv,_,hlo,hup,hd⟩ | ⟨eqv,_⟩) | (⟨equ,_⟩ | ⟨equ,_⟩)
    · have hstep : v.1 = u.1+1 := congrArg Prod.fst eqv
      have hx : u.1 = i.val+1 := by omega
      exact hd (by rw [hx, col _ (by omega), col _ (by omega)])
    · have : v.1 = u.1 := by rw [eqv]
      omega
    · have : u.1 = v.1+1 := congrArg Prod.fst equ
      omega
    · have : u.1 = v.1 := by rw [equ]
      omega
  have inv : ∀ {v : Vertex}, Relation.ReflTransGen
      (fun p q => positiveEdge a p q ∨ positiveEdge a q p) (0,r+1) v → v.1 ≤ i.val+1 := by
    intro v h
    induction h with
    | refl => exact Nat.zero_le _
    | tail _ e ih => exact keep _ _ e ih
  have := inv path
  change w+2 ≤ i.val+1 at this
  omega
theorem sol : OMA.R_mo_463658_R1.H1 := by
  classical
  intro w r
  let column := Fin (2*r+2) → Bool
  let good := {c : column // c ≠ fun _ => true}
  let f : {a : CellColouring w r // crossing a} → (Fin w → good) :=
    fun a i => ⟨a.val i, fun hi => monochrome_column_blocks a.val i hi a.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have hc : Fintype.card good = 2^(2*r+2)-1 := by
    change Fintype.card {c : column // ¬ c = (fun _ => true)} = _
    rw [Fintype.card_subtype_compl]
    simp [column]
  change (Finset.univ.filter (@crossing w r)).card ≤ _
  rw [← Fintype.card_subtype]
  calc
    _ ≤ Fintype.card (Fin w → good) := Fintype.card_le_of_injective f hf
    _ = _ := by simp [hc]
end OMA.P_mo_463658_R1_H1
namespace OMA.P_mo_463658_R1_H2
open OMA.S_mo_463658 Finset
private lemma accessible_step {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v z : Vertex}
    (huv : accessible a b u v)
    (hz : 1 ≤ z.1 ∧ z.1 ≤ w ∧ z.2 < 2 * r + 2 ∧ colour a z.1 z.2 = b)
    (hadj : adjacent v z) :
    accessible a b u z := by
  obtain ⟨hu, hv, hpath⟩ := huv
  exact ⟨hu, hz, Relation.ReflTransGen.tail hpath ⟨hv, hz, hadj⟩⟩
private lemma accessible_refl {w r : ℕ} {a : CellColouring w r} {b : Bool} {u : Vertex}
    (hu : 1 ≤ u.1 ∧ u.1 ≤ w ∧ u.2 < 2 * r + 2 ∧ colour a u.1 u.2 = b) :
    accessible a b u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩
private lemma colour_side {w r : ℕ} (a : CellColouring w r) {x y : ℕ}
    (hx : x = 0 ∨ w < x) : colour a x y = decide (y ≤ r) := by
  unfold colour
  have hnot : ¬ (0 < x ∧ x ≤ w) := by omega
  simp [hnot]
private lemma four_bool_xor_even (b₁ b₂ b₃ b₄ : Bool) :
    Even ((if b₁ ≠ b₄ then 1 else 0) + (if b₂ ≠ b₃ then 1 else 0) +
      (if b₁ ≠ b₂ then 1 else 0) + (if b₃ ≠ b₄ then 1 else 0)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
private lemma sum_deg_even {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    Even (∑ v : α, (H.neighborFinset v).card) := by
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree] at h
  rw [h]
  exact even_two_mul _
private lemma reachable_of_unique_odd_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (hs : (G.neighborFinset s).card = 1)
    (heven : ∀ v : V, v ≠ s → v ≠ t → Even (G.neighborFinset v).card) :
    G.Reachable s t := by
  classical
  by_contra hnr
  let C : Set V := { v : V | G.Reachable s v }
  let H : SimpleGraph C := G.induce C
  have hsum_even : Even (∑ v : C, (G.neighborFinset v.val).card) := by
    have heq : (∑ v : C, (G.neighborFinset v.val).card) = ∑ v : C, (H.neighborFinset v).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (Finset.card_bij (fun (u : C) _ => u.val)
        (fun u hu => by simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.induce_adj] at hu ⊢; exact hu)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun u hu => by
          simp only [SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, v.property.trans (SimpleGraph.Adj.reachable hu)⟩, by simp [H, hu], rfl⟩)).symm
    rw [heq]
    exact sum_deg_even H
  let s0 : C := ⟨s, SimpleGraph.Reachable.refl s⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : C => (G.neighborFinset v.val).card) (Finset.mem_univ s0)
  have hrest_even : Even (∑ v ∈ Finset.univ.erase s0, (G.neighborFinset v.val).card) := by
    refine Finset.even_sum _ fun v hv => heven v.val ?_ ?_
    · intro h; exact (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    · intro h; exact hnr (h ▸ v.property)
  rw [← hsplit, show (G.neighborFinset s0.val).card = 1 from hs] at hsum_even
  obtain ⟨k, hk⟩ := hrest_even
  obtain ⟨m, hm⟩ := hsum_even
  omega
theorem sol : OMA.R_mo_463658_R1.H2 := by
  classical
  intro w r a hncross
  by_contra hnarm
  apply hncross
  let Atrue : ℕ → ℕ → Prop := fun x y => ∃ x₀ : ℕ, accessible a true (x₀, r + 1) (x, y)
  let Afalse : ℕ → ℕ → Prop := fun x y => ∃ x₀ : ℕ, accessible a false (x₀, r) (x, y)
  let inS : ℕ → ℕ → Bool := fun x y => decide ((y ≤ r ∧ ¬ Afalse x y) ∨ (r + 1 ≤ y ∧ Atrue x y))
  have hAtrue_prop : ∀ x y, Atrue x y → 1 ≤ x ∧ x ≤ w ∧ y < 2 * r + 2 ∧ colour a x y = true := by
    rintro x y ⟨x₀, _, hv, _⟩
    exact hv
  have hAfalse_prop : ∀ x y, Afalse x y → 1 ≤ x ∧ x ≤ w ∧ y < 2 * r + 2 ∧ colour a x y = false := by
    rintro x y ⟨x₀, _, hv, _⟩
    exact hv
  have hno_top : ∀ x, ¬ Atrue x (2 * r + 1) := by
    rintro x ⟨x₀, hacc⟩
    exact hnarm ⟨x₀, x, Or.inl hacc⟩
  have hno_bot : ∀ x, ¬ Afalse x 0 := by
    rintro x ⟨x₀, hacc⟩
    exact hnarm ⟨x₀, x, Or.inr hacc⟩
  have hinS_bot : ∀ x, inS x 0 = true := by
    intro x
    simp only [inS, decide_eq_true_eq]
    exact Or.inl ⟨Nat.zero_le r, hno_bot x⟩
  have hinS_top : ∀ x, inS x (2 * r + 1) = false := by
    intro x
    simp only [inS, decide_eq_false_iff_not]
    rintro (⟨hle, _⟩ | ⟨_, ht⟩)
    · omega
    · exact hno_top x ht
  have hinS_side : ∀ x y, (x = 0 ∨ w < x) → inS x y = decide (y ≤ r) := by
    intro x y hx
    have hnt : ¬ Atrue x y := fun h => by have := hAtrue_prop x y h; omega
    have hnf : ¬ Afalse x y := fun h => by have := hAfalse_prop x y h; omega
    by_cases hy : y ≤ r
    · simp [inS, hy, hnf]
    · simp [inS, hy, hnt]
  have hboundary_colour : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      x₁ ≤ w + 1 → x₂ ≤ w + 1 → y₁ < 2 * r + 2 → y₂ < 2 * r + 2 →
      adjacent (x₁, y₁) (x₂, y₂) →
      inS x₁ y₁ = true → inS x₂ y₂ = false →
      colour a x₁ y₁ = true ∧ colour a x₂ y₂ = false := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ hadj hS1 hS2
    simp only [inS, decide_eq_true_eq] at hS1
    simp only [inS, decide_eq_false_iff_not] at hS2
    have hS2' : (y₂ ≤ r → Afalse x₂ y₂) ∧ (r + 1 ≤ y₂ → ¬ Atrue x₂ y₂) := by
      constructor
      · intro h; by_contra hnf; exact hS2 (Or.inl ⟨h, hnf⟩)
      · intro h ht; exact hS2 (Or.inr ⟨h, ht⟩)
    rcases hS1 with ⟨hy1, hnf1⟩ | ⟨hy1, ht1⟩
    · by_cases hy2 : y₂ ≤ r
      · have hf2 : Afalse x₂ y₂ := hS2'.1 hy2
        have hc2 : colour a x₂ y₂ = false := (hAfalse_prop x₂ y₂ hf2).2.2.2
        have hc1 : colour a x₁ y₁ = true := by
          by_cases h1 : 1 ≤ x₁ ∧ x₁ ≤ w
          · cases hcol : colour a x₁ y₁
            · exfalso
              obtain ⟨x₀, hacc⟩ := hf2
              have hadj' : adjacent (x₂, y₂) (x₁, y₁) := by
                rcases hadj with h | h | h | h <;> simp_all [adjacent]
              exact hnf1 ⟨x₀, accessible_step hacc ⟨h1.1, h1.2, hy₁, hcol⟩ hadj'⟩
            · rfl
          · rw [colour_side a (by omega)]
            simp [hy1]
        exact ⟨hc1, hc2⟩
      · have hy2' : r + 1 ≤ y₂ := by omega
        have hnt2 : ¬ Atrue x₂ y₂ := hS2'.2 hy2'
        have hy1eq : y₁ = r := by rcases hadj with h | h | h | h <;> simp at h <;> omega
        have hy2eq : y₂ = r + 1 := by rcases hadj with h | h | h | h <;> simp at h <;> omega
        have hc1 : colour a x₁ y₁ = true := by
          by_cases h1 : 1 ≤ x₁ ∧ x₁ ≤ w
          · cases hcol : colour a x₁ y₁
            · exfalso
              have hr1 : accessible a false (x₁, r) (x₁, y₁) := by
                have hpair : (x₁, r) = (x₁, y₁) := Prod.ext rfl hy1eq.symm
                rw [hpair]
                exact accessible_refl ⟨h1.1, h1.2, hy₁, hcol⟩
              exact hnf1 ⟨x₁, hr1⟩
            · rfl
          · rw [colour_side a (by omega)]
            simp [hy1]
        have hc2 : colour a x₂ y₂ = false := by
          by_cases h2 : 1 ≤ x₂ ∧ x₂ ≤ w
          · cases hcol : colour a x₂ y₂
            · rfl
            · exfalso
              have hr2 : accessible a true (x₂, r + 1) (x₂, y₂) := by
                have hpair : (x₂, r + 1) = (x₂, y₂) := Prod.ext rfl hy2eq.symm
                rw [hpair]
                exact accessible_refl ⟨h2.1, h2.2, hy₂, hcol⟩
              exact hnt2 ⟨x₂, hr2⟩
          · rw [colour_side a (by omega)]
            simp [hy2]
        exact ⟨hc1, hc2⟩
    · have hc1 : colour a x₁ y₁ = true := (hAtrue_prop x₁ y₁ ht1).2.2.2
      by_cases hy2 : y₂ ≤ r
      · have hf2 : Afalse x₂ y₂ := hS2'.1 hy2
        exact ⟨hc1, (hAfalse_prop x₂ y₂ hf2).2.2.2⟩
      · have hy2' : r + 1 ≤ y₂ := by omega
        have hnt2 : ¬ Atrue x₂ y₂ := hS2'.2 hy2'
        have hc2 : colour a x₂ y₂ = false := by
          by_cases h2 : 1 ≤ x₂ ∧ x₂ ≤ w
          · cases hcol : colour a x₂ y₂
            · rfl
            · exfalso
              obtain ⟨x₀, hacc⟩ := ht1
              exact hnt2 ⟨x₀, accessible_step hacc ⟨h2.1, h2.2, hy₂, hcol⟩ hadj⟩
          · rw [colour_side a (by omega)]
            simp [hy2]
        exact ⟨hc1, hc2⟩
  have hboundary_ne : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      x₁ ≤ w + 1 → x₂ ≤ w + 1 → y₁ < 2 * r + 2 → y₂ < 2 * r + 2 →
      adjacent (x₁, y₁) (x₂, y₂) →
      inS x₁ y₁ ≠ inS x₂ y₂ →
      colour a x₁ y₁ ≠ colour a x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ hadj hne
    cases h1 : inS x₁ y₁ <;> cases h2 : inS x₂ y₂
    · exact (hne (h1.trans h2.symm)).elim
    · have hadj' : adjacent (x₂, y₂) (x₁, y₁) := by
        rcases hadj with h | h | h | h <;> simp_all [adjacent]
      have ⟨hc2, hc1⟩ := hboundary_colour hx₂ hx₁ hy₂ hy₁ hadj' h2 h1
      rw [hc1, hc2]; decide
    · have ⟨hc1, hc2⟩ := hboundary_colour hx₁ hx₂ hy₁ hy₂ hadj h1 h2
      rw [hc1, hc2]; decide
    · exact (hne (h1.trans h2.symm)).elim
  let V := Fin (w + 3) × Fin (2 * r + 1)
  let dirAdj : V → V → Prop := fun u v =>
    (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val ∧ inS u.1.val u.2.val ≠ inS u.1.val (u.2.val + 1)) ∨
    (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1 ∧ 0 < u.1.val ∧ u.1.val < w + 2 ∧
      inS (u.1.val - 1) (u.2.val + 1) ≠ inS u.1.val (u.2.val + 1))
  let G : SimpleGraph V :=
    { Adj := fun u v => dirAdj u v ∨ dirAdj v u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with (⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) | (⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) <;> omega⟩ }
  let emb : V → Vertex := fun v => (v.1.val, v.2.val + 1)
  have hG_to_pos : ∀ {u v : V}, G.Adj u v →
      positiveEdge a (emb u) (emb v) ∨ positiveEdge a (emb v) (emb u) := by
    have hdir : ∀ {u v : V}, dirAdj u v → positiveEdge a (emb u) (emb v) := by
      intro u v h
      have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
      rcases h with ⟨hx, hy, hne⟩ | ⟨hx, hy, hpos, hlt, hne⟩
      · left
        have hcol := hboundary_ne (x₁ := u.1.val) (y₁ := u.2.val) (x₂ := u.1.val) (y₂ := u.2.val + 1)
          (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) hne
        refine ⟨by simp [emb, hx, hy], by simp [emb]; omega, by simp [emb], by simp [emb]; omega, ?_⟩
        simpa [emb] using hcol
      · right
        have hcol := hboundary_ne (x₁ := u.1.val - 1) (y₁ := u.2.val + 1) (x₂ := u.1.val) (y₂ := u.2.val + 1)
          (by omega) (by omega) (by omega) (by omega) (Or.inl (by simp; omega)) hne
        refine ⟨by simp [emb, hx, hy], by dsimp [emb]; omega, by dsimp [emb]; omega, by dsimp [emb]; omega, by dsimp [emb]; omega, ?_⟩
        simpa [emb] using hcol
    intro u v h
    rcases h with h | h
    · exact Or.inl (hdir h)
    · exact Or.inr (hdir h)
  let vStart : V := (⟨0, by omega⟩, ⟨r, by omega⟩)
  let vGoal : V := (⟨w + 2, by omega⟩, ⟨r, by omega⟩)
  have hdeg_left : ∀ y : Fin (2 * r + 1),
      (G.neighborFinset (⟨0, by omega⟩, y)).card = if y.val = r then 1 else 0 := by
    intro y
    have hside : inS 0 y.val ≠ inS 0 (y.val + 1) ↔ y.val = r := by
      rw [hinS_side 0 y.val (Or.inl rfl), hinS_side 0 (y.val + 1) (Or.inl rfl)]
      by_cases hy : y.val = r
      · rw [hy]; simp
      · by_cases hlt : y.val < r
        · have h1 : y.val ≤ r := by omega
          have h2 : y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
        · have h1 : ¬ y.val ≤ r := by omega
          have h2 : ¬ y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
    by_cases hy : y.val = r
    · rw [if_pos hy]
      have hset : G.neighborFinset (⟨0, by omega⟩, y) = {(⟨1, by omega⟩, y)} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, G, dirAdj]
        constructor
        · rintro ((⟨hx, hy', _⟩ | ⟨_, _, hpos, _, _⟩) | (⟨hx, _, _⟩ | ⟨_, _, hpos, _, _⟩))
          · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · omega
          · omega
          · omega
        · rintro rfl
          left; left
          exact ⟨rfl, rfl, hside.mpr hy⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hy]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [SimpleGraph.mem_neighborFinset, G, dirAdj] at hv
      rcases hv with (⟨_, _, hne⟩ | ⟨_, _, hpos, _, _⟩) | (⟨hx, _, _⟩ | ⟨_, _, hpos, _, _⟩)
      · exact hy (hside.mp hne)
      · omega
      · omega
      · omega
  have hdeg_right : ∀ y : Fin (2 * r + 1),
      (G.neighborFinset (⟨w + 2, by omega⟩, y)).card = if y.val = r then 1 else 0 := by
    intro y
    have hside : inS (w + 1) y.val ≠ inS (w + 1) (y.val + 1) ↔ y.val = r := by
      rw [hinS_side (w + 1) y.val (Or.inr (by omega)), hinS_side (w + 1) (y.val + 1) (Or.inr (by omega))]
      by_cases hy : y.val = r
      · rw [hy]; simp
      · by_cases hlt : y.val < r
        · have h1 : y.val ≤ r := by omega
          have h2 : y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
        · have h1 : ¬ y.val ≤ r := by omega
          have h2 : ¬ y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
    by_cases hy : y.val = r
    · rw [if_pos hy]
      have hset : G.neighborFinset (⟨w + 2, by omega⟩, y) = {(⟨w + 1, by omega⟩, y)} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, G, dirAdj]
        constructor
        · rintro ((⟨hx, _, _⟩ | ⟨_, _, _, hlt, _⟩) | (⟨hx, hy', _⟩ | ⟨_, _, _, hlt, _⟩))
          · have := v.1.isLt; omega
          · omega
          · exact Prod.ext (Fin.ext (by simp only at hx ⊢; omega))
              (Fin.ext (by simp only at hy' ⊢; omega))
          · omega
        · rintro rfl
          right; left
          exact ⟨rfl, rfl, hside.mpr hy⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hy]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [SimpleGraph.mem_neighborFinset, G, dirAdj] at hv
      have := v.1.isLt
      rcases hv with (⟨hx, _, _⟩ | ⟨_, _, _, hlt, _⟩) | (⟨hx, hy', hne⟩ | ⟨_, _, _, hlt, _⟩)
      · omega
      · omega
      · have hvx : v.1.val = w + 1 := by omega
        have hvy : v.2.val = y.val := by omega
        rw [hvx, hvy] at hne
        exact hy (hside.mp hne)
      · omega
  have hdeg_int : ∀ (x : Fin (w + 3)) (y : Fin (2 * r + 1)),
      0 < x.val → x.val < w + 2 → Even (G.neighborFinset (x, y)).card := by
    intro x y hx0 hxw
    let sL : Finset V := if inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
      then {(⟨x.val - 1, by omega⟩, y)} else ∅
    let sR : Finset V := if inS x.val y.val ≠ inS x.val (y.val + 1)
      then {(⟨x.val + 1, by omega⟩, y)} else ∅
    let sD : Finset V := if h : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
      then {(x, ⟨y.val - 1, by omega⟩)} else ∅
    let sU : Finset V := if h : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
      then {(x, ⟨y.val + 1, h.1⟩)} else ∅
    have hunion : G.neighborFinset (x, y) = sL ∪ sR ∪ sD ∪ sU := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, G, dirAdj]
      constructor
      · rintro ((⟨hx, hy, hne⟩ | ⟨hx, hy, _, _, hne⟩) | (⟨hx, hy, hne⟩ | ⟨hx, hy, _, _, hne⟩))
        · left; left; right
          simp only [sR, if_pos hne, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · right
          have hcond : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) :=
            ⟨by omega, hne⟩
          simp only [sU, dif_pos hcond, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · left; left; left
          have hvx : v.1.val = x.val - 1 := by omega
          have hvy : v.2.val = y.val := by omega
          rw [hvx, hvy] at hne
          simp only [sL, if_pos hne, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · left; right
          have hvx : v.1.val = x.val := by omega
          have hvy : v.2.val + 1 = y.val := by omega
          rw [hvx, hvy] at hne
          have hcond : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val := ⟨by omega, hne⟩
          simp only [sD, dif_pos hcond, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by dsimp; omega))
      · rintro (((h | h) | h) | h)
        · by_cases hc : inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
          · simp only [sL, if_pos hc, Finset.mem_singleton] at h
            subst h; right; left; exact ⟨by dsimp; omega, rfl, hc⟩
          · simp [sL, if_neg hc] at h
        · by_cases hc : inS x.val y.val ≠ inS x.val (y.val + 1)
          · simp only [sR, if_pos hc, Finset.mem_singleton] at h
            subst h; left; left; exact ⟨rfl, rfl, hc⟩
          · simp [sR, if_neg hc] at h
        · by_cases hc : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
          · simp only [sD, dif_pos hc, Finset.mem_singleton] at h
            subst h; right; right
            refine ⟨rfl, by dsimp; omega, hx0, hxw, ?_⟩
            simpa [show y.val - 1 + 1 = y.val by omega] using hc.2
          · simp [sD, dif_neg hc] at h
        · by_cases hc : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
          · simp only [sU, dif_pos hc, Finset.mem_singleton] at h
            subst h; left; right
            exact ⟨rfl, rfl, hx0, hxw, hc.2⟩
          · simp [sU, dif_neg hc] at h
    have hsL_sub : ∀ v ∈ sL, v.1.val = x.val - 1 := by
      intro v hv; dsimp only [sL] at hv
      by_cases h : inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
      · rw [if_pos h, Finset.mem_singleton] at hv; subst hv; rfl
      · rw [if_neg h] at hv; simp at hv
    have hsR_sub : ∀ v ∈ sR, v.1.val = x.val + 1 := by
      intro v hv; dsimp only [sR] at hv
      by_cases h : inS x.val y.val ≠ inS x.val (y.val + 1)
      · rw [if_pos h, Finset.mem_singleton] at hv; subst hv; rfl
      · rw [if_neg h] at hv; simp at hv
    have hsD_sub : ∀ v ∈ sD, v.1.val = x.val ∧ v.2.val = y.val - 1 := by
      intro v hv; dsimp only [sD] at hv
      by_cases h : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
      · rw [dif_pos h, Finset.mem_singleton] at hv; subst hv; exact ⟨rfl, rfl⟩
      · rw [dif_neg h] at hv; simp at hv
    have hsU_sub : ∀ v ∈ sU, v.1.val = x.val ∧ v.2.val = y.val + 1 := by
      intro v hv; dsimp only [sU] at hv
      by_cases h : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
      · rw [dif_pos h, Finset.mem_singleton] at hv; subst hv; exact ⟨rfl, rfl⟩
      · rw [dif_neg h] at hv; simp at hv
    have hd1 : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := hsL_sub v h1; have := hsR_sub v h2; omega
    have hd2 : Disjoint (sL ∪ sR) sD := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hD := (hsD_sub v h2).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := hsL_sub v h1; omega
      · have := hsR_sub v h1; omega
    have hd3 : Disjoint (sL ∪ sR ∪ sD) sU := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have ⟨hUx, hUy⟩ := hsU_sub v h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · have := hsL_sub v h1; omega
        · have := hsR_sub v h1; omega
      · have ⟨_, hDy⟩ := hsD_sub v h1; omega
    rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
    have hcL : sL.card = if inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1) then 1 else 0 := by
      dsimp only [sL]; split_ifs <;> simp
    have hcR : sR.card = if inS x.val y.val ≠ inS x.val (y.val + 1) then 1 else 0 := by
      dsimp only [sR]; split_ifs <;> simp
    have hcD : sD.card = if inS (x.val - 1) y.val ≠ inS x.val y.val then 1 else 0 := by
      dsimp only [sD]
      by_cases hy0 : 0 < y.val
      · by_cases hne : inS (x.val - 1) y.val ≠ inS x.val y.val
        · simp [hy0, hne]
        · simp [hy0, hne]
      · have hyz : y.val = 0 := by omega
        have heq : inS (x.val - 1) y.val = inS x.val y.val := by
          rw [hyz, hinS_bot, hinS_bot]
        simp [hy0, heq]
    have hcU : sU.card = if inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) then 1 else 0 := by
      dsimp only [sU]
      by_cases hy1 : y.val + 1 < 2 * r + 1
      · by_cases hne : inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
        · simp [hy1, hne]
        · simp [hy1, hne]
      · have hyt : y.val + 1 = 2 * r + 1 := by omega
        have heq : inS (x.val - 1) (y.val + 1) = inS x.val (y.val + 1) := by
          rw [hyt, hinS_top, hinS_top]
        simp [hy1, heq]
    rw [hcL, hcR, hcD, hcU]
    have h4 := four_bool_xor_even (inS (x.val - 1) y.val) (inS x.val y.val)
      (inS x.val (y.val + 1)) (inS (x.val - 1) (y.val + 1))
    have hswap : (if inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) then 1 else 0) =
        (if inS x.val (y.val + 1) ≠ inS (x.val - 1) (y.val + 1) then 1 else 0) := by
      cases inS (x.val - 1) (y.val + 1) <;> cases inS x.val (y.val + 1) <;> decide
    rw [hswap]
    exact h4
  have hreach : G.Reachable vStart vGoal := by
    refine reachable_of_unique_odd_deg G vStart vGoal ?_ ?_
    · simpa [vStart] using hdeg_left ⟨r, by omega⟩
    · rintro ⟨x, y⟩ hvne hvgne
      by_cases hx0 : x.val = 0
      · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
        have hyne : y.val ≠ r := fun hyr => hvne (Prod.ext hx' (Fin.ext hyr))
        rw [hx', hdeg_left y, if_neg hyne]
        exact ⟨0, rfl⟩
      · by_cases hxw : x.val = w + 2
        · have hx' : x = ⟨w + 2, by omega⟩ := Fin.ext hxw
          have hyne : y.val ≠ r := fun hyr => hvgne (Prod.ext hx' (Fin.ext hyr))
          rw [hx', hdeg_right y, if_neg hyne]
          exact ⟨0, rfl⟩
        · exact hdeg_int x y (by omega) (by have := x.isLt; omega)
  obtain ⟨walk⟩ := hreach
  have hwalk : ∀ {u v : V}, G.Walk u v →
      Relation.ReflTransGen (fun p q => positiveEdge a p q ∨ positiveEdge a q p) (emb u) (emb v) := by
    intro u v p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head (hG_to_pos hadj) ih
  exact hwalk walk
end OMA.P_mo_463658_R1_H2
namespace OMA.P_mo_463658_R1_H3
open OMA.S_mo_463658 Finset
open scoped Classical
section FiniteBernoulli
variable {V : Type} [Fintype V]
private noncomputable def wt (p : V → ℝ) (ω : V → Bool) : ℝ :=
  ∏ v : V, if ω v then p v else 1 - p v
private noncomputable def prob (p : V → ℝ) (A : (V → Bool) → Prop) : ℝ :=
  ∑ ω : V → Bool, if A ω then wt p ω else 0
private def Increasing (A : (V → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : V → Bool, (∀ v, ω₁ v = true → ω₂ v = true) → A ω₁ → A ω₂
private def Decreasing (A : (V → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : V → Bool, (∀ v, ω₁ v = true → ω₂ v = true) → A ω₂ → A ω₁
private def DependsOn (S : Finset V) (A : (V → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : V → Bool, (∀ v ∈ S, ω₁ v = ω₂ v) → (A ω₁ ↔ A ω₂)
private def Pivotal (A : (V → Bool) → Prop) (v : V) (ω : V → Bool) : Prop :=
  A (Function.update ω v true) ∧ ¬ A (Function.update ω v false)
private def DisjOcc (A B : (V → Bool) → Prop) (ω : V → Bool) : Prop :=
  ∃ K₁ K₂ : Finset V, Disjoint K₁ K₂ ∧
    (∀ v ∈ K₁, ω v = true) ∧ (∀ v ∈ K₂, ω v = true) ∧
    (∀ ω', (∀ v ∈ K₁, ω' v = true) → A ω') ∧
    (∀ ω', (∀ v ∈ K₂, ω' v = true) → B ω')
private lemma wt_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (ω : V → Bool) :
    0 ≤ wt p ω := by
  refine Finset.prod_nonneg fun v _ => ?_
  cases ω v <;> simp [(hp v).1, sub_nonneg.mpr (hp v).2]
private lemma sum_wt_eq_one (p : V → ℝ) : ∑ ω : V → Bool, wt p ω = 1 := by
  unfold wt
  have h := Fintype.prod_sum (fun v (b : Bool) => if b then p v else 1 - p v)
  rw [← h]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [Fintype.sum_bool]
  simp
private lemma prob_true (p : V → ℝ) : prob p (fun _ => True) = 1 := by
  unfold prob; simp [sum_wt_eq_one]
private lemma prob_false (p : V → ℝ) : prob p (fun _ => False) = 0 := by
  unfold prob; simp
private lemma prob_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (A : (V → Bool) → Prop) :
    0 ≤ prob p A :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact wt_nonneg hp ω; exact le_rfl]
private lemma prob_mono {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {A B : (V → Bool) → Prop}
    (hAB : ∀ ω, A ω → B ω) : prob p A ≤ prob p B := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · simp [hA, hAB ω hA]
  · by_cases hB : B ω <;> simp [hA, hB, wt_nonneg hp ω]
private lemma prob_congr {p : V → ℝ} {A B : (V → Bool) → Prop} (h : ∀ ω, A ω ↔ B ω) :
    prob p A = prob p B := by
  unfold prob
  refine Finset.sum_congr rfl fun ω _ => by simp [h ω]
private lemma prob_le_one {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (A : (V → Bool) → Prop) :
    prob p A ≤ 1 := by
  calc prob p A ≤ prob p (fun _ => True) := prob_mono hp (fun _ _ => trivial)
    _ = 1 := prob_true p
private lemma prob_add_compl (p : V → ℝ) (A : (V → Bool) → Prop) :
    prob p A + prob p (fun ω => ¬ A ω) = 1 := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← sum_wt_eq_one p]
  refine Finset.sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]
private lemma prob_compl (p : V → ℝ) (A : (V → Bool) → Prop) :
    prob p (fun ω => ¬ A ω) = 1 - prob p A := by
  linarith [prob_add_compl p A]
private lemma prob_or_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (A B : (V → Bool) → Prop) :
    prob p (fun ω => A ω ∨ B ω) ≤ prob p A + prob p B := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, wt_nonneg hp ω]
private lemma prob_exists_finset_le {ι : Type*} (s : Finset ι) {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (A : ι → (V → Bool) → Prop) :
    prob p (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob p (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob_false]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (fun ω => ∃ i ∈ insert a s, A i ω) = (fun ω => A a ω ∨ ∃ i ∈ s, A i ω) := by
      funext ω; simp
    rw [heq]
    exact le_trans (prob_or_le hp _ _) (add_le_add le_rfl ih)
private lemma prob_equiv {W : Type} [Fintype W] (e : V ≃ W)
    (p : W → ℝ) (A : (W → Bool) → Prop) :
    prob p A = prob (fun v => p (e v)) (fun ω => A (fun w => ω (e.symm w))) := by
  unfold prob
  refine Finset.sum_bij (fun ω _ => fun v => ω (e v)) (fun _ _ => Finset.mem_univ _)
    (fun ω₁ _ ω₂ _ h => by funext w; have := congrFun h (e.symm w); simpa using this)
    (fun ω _ => ⟨fun w => ω (e.symm w), Finset.mem_univ _, by funext v; simp⟩)
    (fun ω _ => ?_)
  have hA : A ω ↔ A (fun w => ω (e (e.symm w))) := by simp
  have hwt : wt p ω = wt (fun v => p (e v)) (fun v => ω (e v)) := by
    unfold wt
    exact (Equiv.prod_comp e (fun w => if ω w then p w else 1 - p w)).symm
  by_cases h : A ω
  · rw [if_pos h, if_pos (hA.mp h), hwt]
  · rw [if_neg h, if_neg (fun h' => h (hA.mpr h'))]
private lemma prob_bit_flip (p : V → ℝ) (A : (V → Bool) → Prop) :
    prob p A = prob (fun v => 1 - p v) (fun ω => A (fun v => !(ω v))) := by
  unfold prob
  refine Finset.sum_bij (fun ω _ => fun v => !(ω v)) (fun _ _ => Finset.mem_univ _)
    (fun ω₁ _ ω₂ _ h => by funext v; have := congrFun h v; cases h1 : ω₁ v <;> cases h2 : ω₂ v <;> simp_all)
    (fun ω _ => ⟨fun v => !(ω v), Finset.mem_univ _, by funext v; simp⟩)
    (fun ω _ => ?_)
  have hwt : wt p ω = wt (fun v => 1 - p v) (fun v => !(ω v)) := by
    unfold wt
    refine Finset.prod_congr rfl fun v _ => ?_
    cases h : ω v <;> simp [h]
  have hA : (fun v => !(!(ω v))) = ω := by funext v; simp
  dsimp only
  by_cases h : A ω
  · rw [if_pos h, if_pos (by rwa [hA]), hwt]
  · rw [if_neg h, if_neg (by rwa [hA])]
private lemma prob_half_eq_card_div (A : (V → Bool) → Prop) :
    prob (fun _ : V => (1 / 2 : ℝ)) A =
      (((Finset.univ : Finset (V → Bool)).filter A).card : ℝ) / ((Fintype.card (V → Bool)) : ℝ) := by
  unfold prob
  have hwt : ∀ ω : V → Bool, wt (fun _ : V => (1 / 2 : ℝ)) ω = (1 / 2 : ℝ) ^ Fintype.card V := by
    intro ω
    unfold wt
    have h1 : ∀ v : V, (if ω v then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun v => by
      cases ω v <;> norm_num
    simp_rw [h1]
    simp
  simp_rw [hwt]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]
private lemma prob_split (p : V → ℝ) (v₀ : V) (A : (V → Bool) → Prop) :
    prob p A =
      p v₀ * prob (fun u : {u : V // u ≠ v₀} => p u.val)
          (fun ω' => A (fun v => if h : v = v₀ then true else ω' ⟨v, h⟩)) +
      (1 - p v₀) * prob (fun u : {u : V // u ≠ v₀} => p u.val)
          (fun ω' => A (fun v => if h : v = v₀ then false else ω' ⟨v, h⟩)) := by
  let e : (V → Bool) ≃ Bool × ({u : V // u ≠ v₀} → Bool) :=
    { toFun := fun ω => (ω v₀, fun u => ω u.val)
      invFun := fun p => fun v => if h : v = v₀ then p.1 else p.2 ⟨v, h⟩
      left_inv := fun ω => by funext v; by_cases h : v = v₀ <;> simp [h]
      right_inv := fun ⟨b, ω'⟩ => by
        ext
        · simp
        · rename_i u; simp [u.property] }
  unfold prob
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hwt : ∀ (b : Bool) (ω' : {u : V // u ≠ v₀} → Bool),
      wt p (e.symm (b, ω')) =
        (if b then p v₀ else 1 - p v₀) * wt (fun u : {u : V // u ≠ v₀} => p u.val) ω' := by
    intro b ω'
    unfold wt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, by simp⟩)
        (fun u hu => by simp [e, (Finset.mem_erase.mp hu).1])
  have hsum : ∀ b : Bool,
      ∑ ω' : {u : V // u ≠ v₀} → Bool, (if A (e.symm (b, ω')) then wt p (e.symm (b, ω')) else 0) =
      (if b then p v₀ else 1 - p v₀) *
        ∑ ω' : {u : V // u ≠ v₀} → Bool,
          if A (e.symm (b, ω')) then wt (fun u : {u : V // u ≠ v₀} => p u.val) ω' else 0 := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hA : A (e.symm (b, ω'))
    · rw [if_pos hA, if_pos hA, hwt b ω']
    · rw [if_neg hA, if_neg hA, mul_zero]
  rw [hsum true, hsum false]
  simp only [↓reduceIte, Bool.false_eq_true]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω' _ => by
    simp only [e, Equiv.coe_fn_symm_mk]
private lemma prob_indep_of_support {p : V → ℝ} {S T : Finset V} (hST : Disjoint S T)
    {A B : (V → Bool) → Prop} (hA : DependsOn S A) (hB : DependsOn T B) :
    prob p (fun ω => A ω ∧ B ω) = prob p A * prob p B := by
  suffices hgen : ∀ (n : ℕ) {U : Type} [Fintype U],
      Fintype.card U = n → ∀ (q : U → ℝ) (S T : Finset U), Disjoint S T →
      ∀ (A B : (U → Bool) → Prop), DependsOn S A → DependsOn T B →
      prob q (fun ω => A ω ∧ B ω) = prob q A * prob q B by
    exact hgen (Fintype.card V) rfl p S T hST A B hA hB
  intro n
  induction n with
  | zero =>
    intro U _ hcard q S T _ A B _ _
    have hE : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    have huniq : ∀ ω₁ ω₂ : U → Bool, ω₁ = ω₂ := fun ω₁ ω₂ => funext fun u => hE.elim u
    let ω₀ : U → Bool := fun u => hE.elim u
    have hprob : ∀ C : (U → Bool) → Prop, prob q C = if C ω₀ then 1 else 0 := by
      intro C
      unfold prob
      have huniv : (Finset.univ : Finset (U → Bool)) = {ω₀} := by
        ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact huniq ω ω₀
      rw [huniv, Finset.sum_singleton]
      have hwt : wt q ω₀ = 1 := by
        unfold wt; exact Finset.prod_eq_one fun u _ => hE.elim u
      rw [hwt]
    rw [hprob, hprob, hprob]
    by_cases h1 : A ω₀ <;> by_cases h2 : B ω₀ <;> simp [h1, h2]
  | succ k ih =>
    intro U _ hcard q S T hST A B hA hB
    have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    let U' := {u : U // u ≠ v₀}
    have hcard' : Fintype.card U' = k := by
      have h1 : Fintype.card {x : U // x = v₀} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1, hcard]; omega
    let lift : Bool → (U' → Bool) → (U → Bool) := fun b ω' v => if h : v = v₀ then b else ω' ⟨v, h⟩
    let q' : U' → ℝ := fun u => q u.val
    let S' : Finset U' := Finset.univ.filter (fun u => u.val ∈ S)
    let T' : Finset U' := Finset.univ.filter (fun u => u.val ∈ T)
    have hST' : Disjoint S' T' := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact Finset.disjoint_left.mp hST (mem_filter.mp hu1).2 (mem_filter.mp hu2).2
    have hdepA : ∀ b, DependsOn S' (fun ω' => A (lift b ω')) := by
      intro b ω₁ ω₂ heq
      refine hA _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h]
      · simp only [lift, dif_neg h]; exact heq ⟨v, h⟩ (mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have hdepB : ∀ b, DependsOn T' (fun ω' => B (lift b ω')) := by
      intro b ω₁ ω₂ heq
      refine hB _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h]
      · simp only [lift, dif_neg h]; exact heq ⟨v, h⟩ (mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [prob_split q v₀ (fun ω => A ω ∧ B ω), prob_split q v₀ A, prob_split q v₀ B]
    have h1 := ih hcard' q' S' T' hST' _ _ (hdepA true) (hdepB true)
    have h2 := ih hcard' q' S' T' hST' _ _ (hdepA false) (hdepB false)
    change q v₀ * prob q' (fun ω' => A (lift true ω') ∧ B (lift true ω')) +
        (1 - q v₀) * prob q' (fun ω' => A (lift false ω') ∧ B (lift false ω')) = _
    rw [h1, h2]
    by_cases hvS : v₀ ∈ S
    · have hvT : v₀ ∉ T := Finset.disjoint_left.mp hST hvS
      have hBeq : ∀ ω', B (lift true ω') ↔ B (lift false ω') := fun ω' =>
        hB _ _ fun v hv => by
          have hne : v ≠ v₀ := fun heq => hvT (heq ▸ hv)
          simp [lift, hne]
      have hpB : prob q' (fun ω' => B (lift true ω')) = prob q' (fun ω' => B (lift false ω')) :=
        prob_congr hBeq
      change q v₀ * (prob q' (fun ω' => A (lift true ω')) * prob q' (fun ω' => B (lift true ω'))) +
          (1 - q v₀) * (prob q' (fun ω' => A (lift false ω')) * prob q' (fun ω' => B (lift false ω'))) =
          (q v₀ * prob q' (fun ω' => A (lift true ω')) + (1 - q v₀) * prob q' (fun ω' => A (lift false ω'))) *
          (q v₀ * prob q' (fun ω' => B (lift true ω')) + (1 - q v₀) * prob q' (fun ω' => B (lift false ω')))
      rw [hpB]; ring
    · have hAeq : ∀ ω', A (lift true ω') ↔ A (lift false ω') := fun ω' =>
        hA _ _ fun v hv => by
          have hne : v ≠ v₀ := fun heq => hvS (heq ▸ hv)
          simp [lift, hne]
      have hpA : prob q' (fun ω' => A (lift true ω')) = prob q' (fun ω' => A (lift false ω')) :=
        prob_congr hAeq
      change q v₀ * (prob q' (fun ω' => A (lift true ω')) * prob q' (fun ω' => B (lift true ω'))) +
          (1 - q v₀) * (prob q' (fun ω' => A (lift false ω')) * prob q' (fun ω' => B (lift false ω'))) =
          (q v₀ * prob q' (fun ω' => A (lift true ω')) + (1 - q v₀) * prob q' (fun ω' => A (lift false ω'))) *
          (q v₀ * prob q' (fun ω' => B (lift true ω')) + (1 - q v₀) * prob q' (fun ω' => B (lift false ω')))
      rw [hpA]; ring
private lemma prob_fkg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    {A B : (V → Bool) → Prop} (hA : Increasing A) (hB : Increasing B) :
    prob p A * prob p B ≤ prob p (fun ω => A ω ∧ B ω) := by
  suffices hgen : ∀ (n : ℕ) {U : Type} [Fintype U],
      Fintype.card U = n → ∀ (q : U → ℝ), (∀ u, 0 ≤ q u ∧ q u ≤ 1) →
      ∀ (A B : (U → Bool) → Prop), Increasing A → Increasing B →
      prob q A * prob q B ≤ prob q (fun ω => A ω ∧ B ω) by
    exact hgen (Fintype.card V) rfl p hp A B hA hB
  intro n
  induction n with
  | zero =>
    intro U _ hcard q _ A B _ _
    have hE : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    have huniq : ∀ ω₁ ω₂ : U → Bool, ω₁ = ω₂ := fun ω₁ ω₂ => funext fun u => hE.elim u
    let ω₀ : U → Bool := fun u => hE.elim u
    have hprob : ∀ C : (U → Bool) → Prop, prob q C = if C ω₀ then 1 else 0 := by
      intro C; unfold prob
      have huniv : (Finset.univ : Finset (U → Bool)) = {ω₀} := by
        ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact huniq ω ω₀
      rw [huniv, Finset.sum_singleton]; unfold wt
      rw [Finset.prod_eq_one fun u _ => hE.elim u]
    rw [hprob, hprob, hprob]
    by_cases h1 : A ω₀ <;> by_cases h2 : B ω₀ <;> simp [h1, h2]
  | succ k ih =>
    intro U _ hcard q hq A B hA hB
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
    let U' := {u : U // u ≠ v₀}
    have hcard' : Fintype.card U' = k := by
      have h1 : Fintype.card {x : U // x = v₀} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1, hcard]; omega
    let lift : Bool → (U' → Bool) → (U → Bool) := fun b ω' v => if h : v = v₀ then b else ω' ⟨v, h⟩
    let q' : U' → ℝ := fun u => q u.val
    have hq' : ∀ u, 0 ≤ q' u ∧ q' u ≤ 1 := fun u => hq u.val
    have hinc : ∀ (C : (U → Bool) → Prop), Increasing C → ∀ b, Increasing (fun ω' => C (lift b ω')) := by
      intro C hC b ω₁ ω₂ hle
      refine hC _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h] at hv ⊢; exact hv
      · simp only [lift, dif_neg h] at hv ⊢; exact hle ⟨v, h⟩ hv
    have hle_b : ∀ (C : (U → Bool) → Prop), Increasing C →
        ∀ ω', C (lift false ω') → C (lift true ω') := by
      intro C hC ω'
      refine hC _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h] at hv
      · simp [lift, h] at hv ⊢; exact hv
    rw [prob_split q v₀ (fun ω => A ω ∧ B ω), prob_split q v₀ A, prob_split q v₀ B]
    set a₁ := prob q' (fun ω' => A (lift true ω'))
    set a₀ := prob q' (fun ω' => A (lift false ω'))
    set b₁ := prob q' (fun ω' => B (lift true ω'))
    set b₀ := prob q' (fun ω' => B (lift false ω'))
    have ha : a₀ ≤ a₁ := prob_mono hq' (hle_b A hA)
    have hb : b₀ ≤ b₁ := prob_mono hq' (hle_b B hB)
    have h1 := ih hcard' q' hq' _ _ (hinc A hA true) (hinc B hB true)
    have h0 := ih hcard' q' hq' _ _ (hinc A hA false) (hinc B hB false)
    have hq0 := (hq v₀).1
    have hq1 : 0 ≤ 1 - q v₀ := sub_nonneg.mpr (hq v₀).2
    have hcheb : 0 ≤ q v₀ * (1 - q v₀) * (a₁ - a₀) * (b₁ - b₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg hq0 hq1) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
    have hcomb : (q v₀ * a₁ + (1 - q v₀) * a₀) * (q v₀ * b₁ + (1 - q v₀) * b₀) ≤
        q v₀ * (a₁ * b₁) + (1 - q v₀) * (a₀ * b₀) := by linarith
    have hrhs : q v₀ * (a₁ * b₁) + (1 - q v₀) * (a₀ * b₀) ≤
        q v₀ * prob q' (fun ω' => A (lift true ω') ∧ B (lift true ω')) +
        (1 - q v₀) * prob q' (fun ω' => A (lift false ω') ∧ B (lift false ω')) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hq0) (mul_le_mul_of_nonneg_left h0 hq1)
    exact le_trans hcomb hrhs
private lemma prob_fkg_decreasing {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    {A B : (V → Bool) → Prop} (hA : Decreasing A) (hB : Decreasing B) :
    prob p A * prob p B ≤ prob p (fun ω => A ω ∧ B ω) := by
  have hp' : ∀ v, 0 ≤ 1 - p v ∧ 1 - p v ≤ 1 := fun v => ⟨by linarith [(hp v).2], by linarith [(hp v).1]⟩
  have hincA : Increasing (fun ω => A (fun v => !(ω v))) := by
    intro ω₁ ω₂ hle h1
    refine hA _ _ (fun v hv => ?_) h1
    cases h2 : ω₂ v <;> cases h3 : ω₁ v
    · rfl
    · exact absurd (hle v h3) (by simp [h2])
    · simp [h2] at hv
    · simp [h2] at hv
  have hincB : Increasing (fun ω => B (fun v => !(ω v))) := by
    intro ω₁ ω₂ hle h1
    refine hB _ _ (fun v hv => ?_) h1
    cases h2 : ω₂ v <;> cases h3 : ω₁ v
    · rfl
    · exact absurd (hle v h3) (by simp [h2])
    · simp [h2] at hv
    · simp [h2] at hv
  rw [prob_bit_flip p A, prob_bit_flip p B, prob_bit_flip p (fun ω => A ω ∧ B ω)]
  exact prob_fkg hp' hincA hincB
private lemma prob_sqrt_trick {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    {A B : (V → Bool) → Prop} (hA : Increasing A) (hB : Increasing B)
    (heq : prob p A = prob p B) :
    (1 - prob p A) ^ 2 ≤ 1 - prob p (fun ω => A ω ∨ B ω) := by
  have hdecA : Decreasing (fun ω => ¬ A ω) := fun _ _ hle h2 h1 => h2 (hA _ _ hle h1)
  have hdecB : Decreasing (fun ω => ¬ B ω) := fun _ _ hle h2 h1 => h2 (hB _ _ hle h1)
  have hfkg := prob_fkg_decreasing hp hdecA hdecB
  rw [prob_compl, prob_compl, heq] at hfkg
  have hnot : (fun ω => ¬ A ω ∧ ¬ B ω) = (fun ω => ¬ (A ω ∨ B ω)) := by
    funext ω; exact propext not_or.symm
  rw [hnot, prob_compl] at hfkg
  rw [heq]
  linarith [sq (1 - prob p B)]
private lemma prob_mono_p {p q : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (hpq : ∀ v, p v ≤ q v)
    {A : (V → Bool) → Prop} (hA : Increasing A) :
    prob p A ≤ prob q A := by
  suffices hgen : ∀ (n : ℕ) {U : Type} [Fintype U],
      Fintype.card U = n → ∀ (p q : U → ℝ),
      (∀ u, 0 ≤ p u ∧ p u ≤ 1) → (∀ u, 0 ≤ q u ∧ q u ≤ 1) → (∀ u, p u ≤ q u) →
      ∀ (A : (U → Bool) → Prop), Increasing A → prob p A ≤ prob q A by
    exact hgen (Fintype.card V) rfl p q hp hq hpq A hA
  intro n
  induction n with
  | zero =>
    intro U _ hcard p q _ _ _ A _
    have hE : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    have huniq : ∀ ω₁ ω₂ : U → Bool, ω₁ = ω₂ := fun ω₁ ω₂ => funext fun u => hE.elim u
    let ω₀ : U → Bool := fun u => hE.elim u
    have hprob : ∀ r : U → ℝ, prob r A = if A ω₀ then 1 else 0 := by
      intro r; unfold prob
      have huniv : (Finset.univ : Finset (U → Bool)) = {ω₀} := by
        ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact huniq ω ω₀
      rw [huniv, Finset.sum_singleton]; unfold wt
      rw [Finset.prod_eq_one fun u _ => hE.elim u]
    rw [hprob p, hprob q]
  | succ k ih =>
    intro U _ hcard p q hp hq hpq A hA
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
    let U' := {u : U // u ≠ v₀}
    have hcard' : Fintype.card U' = k := by
      have h1 : Fintype.card {x : U // x = v₀} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1, hcard]; omega
    let lift : Bool → (U' → Bool) → (U → Bool) := fun b ω' v => if h : v = v₀ then b else ω' ⟨v, h⟩
    let p' : U' → ℝ := fun u => p u.val
    let q' : U' → ℝ := fun u => q u.val
    have hinc : ∀ b, Increasing (fun ω' => A (lift b ω')) := by
      intro b ω₁ ω₂ hle
      refine hA _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h] at hv ⊢; exact hv
      · simp only [lift, dif_neg h] at hv ⊢; exact hle ⟨v, h⟩ hv
    have hle_b : ∀ ω', A (lift false ω') → A (lift true ω') := by
      intro ω'
      refine hA _ _ fun v hv => ?_
      by_cases h : v = v₀
      · simp [lift, h] at hv
      · simp [lift, h] at hv ⊢; exact hv
    rw [prob_split p v₀ A, prob_split q v₀ A]
    have h1 := ih hcard' p' q' (fun u => hp u.val) (fun u => hq u.val) (fun u => hpq u.val) _ (hinc true)
    have h0 := ih hcard' p' q' (fun u => hp u.val) (fun u => hq u.val) (fun u => hpq u.val) _ (hinc false)
    have hq_le : prob q' (fun ω' => A (lift false ω')) ≤ prob q' (fun ω' => A (lift true ω')) :=
      prob_mono (fun u => hq u.val) hle_b
    have hp0 := (hp v₀).1
    have hp1 : 0 ≤ 1 - p v₀ := sub_nonneg.mpr (hp v₀).2
    have hstep1 : p v₀ * prob p' (fun ω' => A (lift true ω')) +
        (1 - p v₀) * prob p' (fun ω' => A (lift false ω')) ≤
        p v₀ * prob q' (fun ω' => A (lift true ω')) +
        (1 - p v₀) * prob q' (fun ω' => A (lift false ω')) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hp0) (mul_le_mul_of_nonneg_left h0 hp1)
    have hstep2 : p v₀ * prob q' (fun ω' => A (lift true ω')) +
        (1 - p v₀) * prob q' (fun ω' => A (lift false ω')) ≤
        q v₀ * prob q' (fun ω' => A (lift true ω')) +
        (1 - q v₀) * prob q' (fun ω' => A (lift false ω')) := by
      have hdiff : 0 ≤ (q v₀ - p v₀) * (prob q' (fun ω' => A (lift true ω')) -
          prob q' (fun ω' => A (lift false ω'))) :=
        mul_nonneg (sub_nonneg.mpr (hpq v₀)) (sub_nonneg.mpr hq_le)
      linarith
    exact le_trans hstep1 hstep2
private def DisjOn (T : Finset V) (A B : (V → Bool) → Prop) (ω₁ ω₂ : V → Bool) : Prop :=
  ∃ K₁ K₂ : Finset V, Disjoint (K₁ ∩ T) (K₂ ∩ T) ∧
    (∀ v ∈ K₁, ω₁ v = true) ∧ (∀ v ∈ K₂, (if v ∈ T then ω₁ v else ω₂ v) = true) ∧
    (∀ ω, (∀ v ∈ K₁, ω v = true) → A ω) ∧
    (∀ ω, (∀ v ∈ K₂, ω v = true) → B ω)
private lemma prob_bk {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    {A B : (V → Bool) → Prop} (hA : Increasing A) (hB : Increasing B) :
    prob p (DisjOcc A B) ≤ prob p A * prob p B := by
  let E : Finset V → ℝ := fun T =>
    ∑ ω₁ : V → Bool, ∑ ω₂ : V → Bool,
      if DisjOn T A B ω₁ ω₂ then wt p ω₁ * wt p ω₂ else 0
  have hE_univ : E Finset.univ = prob p (DisjOcc A B) := by
    unfold E prob
    have hiff : ∀ ω₁ ω₂ : V → Bool, DisjOn Finset.univ A B ω₁ ω₂ ↔ DisjOcc A B ω₁ := by
      intro ω₁ ω₂
      simp [DisjOn, DisjOcc]
    simp_rw [hiff]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases h : DisjOcc A B ω₁
    · simp only [if_pos h, ← Finset.mul_sum, sum_wt_eq_one, mul_one]
    · simp [h]
  have hE_empty : E ∅ = prob p A * prob p B := by
    unfold E prob
    have hiff : ∀ ω₁ ω₂ : V → Bool, DisjOn ∅ A B ω₁ ω₂ ↔ A ω₁ ∧ B ω₂ := by
      intro ω₁ ω₂
      constructor
      · rintro ⟨K₁, K₂, _, h1, h2, hA1, hB2⟩
        exact ⟨hA1 ω₁ h1, hB2 ω₂ (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Finset.univ.filter (fun v => ω₁ v = true), Finset.univ.filter (fun v => ω₂ v = true),
          by simp, fun v hv => (mem_filter.mp hv).2, fun v hv => by simpa using (mem_filter.mp hv).2,
          fun ω hω => hA ω₁ ω (fun v hv => hω v (mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)) h1,
          fun ω hω => hB ω₂ ω (fun v hv => hω v (mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)) h2⟩
    simp_rw [hiff]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    by_cases h1 : A ω₁ <;> by_cases h2 : B ω₂ <;> simp [h1, h2]
  have hstep : ∀ (v₀ : V) (T : Finset V), v₀ ∉ T → E (insert v₀ T) ≤ E T := by
    intro v₀ T hv₀
    let U' := {u : V // u ≠ v₀}
    let lift : Bool → (U' → Bool) → (V → Bool) := fun b ω' v => if h : v = v₀ then b else ω' ⟨v, h⟩
    let p' : U' → ℝ := fun u => p u.val
    let e : (V → Bool) ≃ Bool × (U' → Bool) :=
      { toFun := fun ω => (ω v₀, fun u => ω u.val)
        invFun := fun x => lift x.1 x.2
        left_inv := fun ω => by funext v; by_cases h : v = v₀ <;> simp [lift, h]
        right_inv := fun ⟨b, ω'⟩ => by
          ext
          · simp [lift]
          · rename_i u; simp [lift, u.property] }
    have hwt_e : ∀ b ω', wt p (lift b ω') = (if b then p v₀ else 1 - p v₀) * wt p' ω' := by
      intro b ω'
      unfold wt
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      congr 1
      · simp [lift]
      · refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, by simp⟩)
          (fun u hu => by simp [lift, p', (Finset.mem_erase.mp hu).1])
    have hE_rew : ∀ S : Finset V, E S =
        ∑ ω₁' : U' → Bool, ∑ ω₂' : U' → Bool,
          (wt p' ω₁' * wt p' ω₂') *
            ∑ b₁ : Bool, ∑ b₂ : Bool,
              if DisjOn S A B (lift b₁ ω₁') (lift b₂ ω₂') then
                (if b₁ then p v₀ else 1 - p v₀) * (if b₂ then p v₀ else 1 - p v₀) else 0 := by
      intro S
      unfold E
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω₁' _ => ?_
      trans (∑ b₁ : Bool, ∑ ω₂' : U' → Bool, ∑ b₂ : Bool,
        if DisjOn S A B (lift b₁ ω₁') (lift b₂ ω₂') then
          wt p (lift b₁ ω₁') * wt p (lift b₂ ω₂') else 0)
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω₂' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases hD : DisjOn S A B (lift b₁ ω₁') (lift b₂ ω₂')
      · rw [if_pos hD, if_pos hD, hwt_e b₁ ω₁', hwt_e b₂ ω₂']; ring
      · rw [if_neg hD, if_neg hD, mul_zero]
    rw [hE_rew (insert v₀ T), hE_rew T]
    refine Finset.sum_le_sum fun ω₁' _ => Finset.sum_le_sum fun ω₂' _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nonneg (fun u => hp u.val) ω₁')
      (wt_nonneg (fun u => hp u.val) ω₂'))
    set P00 := DisjOn T A B (lift false ω₁') (lift false ω₂')
    set P01 := DisjOn T A B (lift false ω₁') (lift true ω₂')
    set P10 := DisjOn T A B (lift true ω₁') (lift false ω₂')
    set P11 := DisjOn T A B (lift true ω₁') (lift true ω₂')
    have hmono : ∀ (b₁ b₂ c₁ c₂ : Bool), (b₁ = true → c₁ = true) → (b₂ = true → c₂ = true) →
        DisjOn T A B (lift b₁ ω₁') (lift b₂ ω₂') → DisjOn T A B (lift c₁ ω₁') (lift c₂ ω₂') := by
      rintro b₁ b₂ c₁ c₂ h1 h2 ⟨K₁, K₂, hdisj, hK1, hK2, hA1, hB2⟩
      refine ⟨K₁, K₂, hdisj, fun v hv => ?_, fun v hv => ?_, hA1, hB2⟩
      · have h := hK1 v hv
        by_cases hvv : v = v₀
        · simp [lift, hvv] at h ⊢; exact h1 h
        · simpa [lift, hvv] using h
      · have h := hK2 v hv
        by_cases hvv : v = v₀
        · subst hvv; simp [hv₀, lift] at h ⊢; exact h2 h
        · by_cases hvT : v ∈ T <;> simpa [hvT, lift, hvv] using h
    have hfalse : ∀ b₂ : Bool, DisjOn (insert v₀ T) A B (lift false ω₁') (lift b₂ ω₂') → P00 := by
      rintro b₂ ⟨K₁, K₂, hdisj, hK1, hK2, hA1, hB2⟩
      refine ⟨K₁, K₂, ?_, hK1, fun v hv => ?_, hA1, hB2⟩
      · refine Finset.disjoint_left.mpr fun v hv1 hv2 => Finset.disjoint_left.mp hdisj
          (mem_inter.mpr ⟨(mem_inter.mp hv1).1, mem_insert_of_mem (mem_inter.mp hv1).2⟩)
          (mem_inter.mpr ⟨(mem_inter.mp hv2).1, mem_insert_of_mem (mem_inter.mp hv2).2⟩)
      · have h := hK2 v hv
        by_cases hvv : v = v₀
        · subst hvv; simp [lift] at h
        · by_cases hvT : v ∈ T <;> simpa [hvT, lift, hvv] using h
    have htrue : ∀ b₂ : Bool, DisjOn (insert v₀ T) A B (lift true ω₁') (lift b₂ ω₂') → P01 ∨ P10 := by
      rintro b₂ ⟨K₁, K₂, hdisj, hK1, hK2, hA1, hB2⟩
      have hnotboth : v₀ ∉ K₁ ∨ v₀ ∉ K₂ := by
        by_contra h
        push Not at h
        exact Finset.disjoint_left.mp hdisj
          (mem_inter.mpr ⟨h.1, mem_insert_self _ _⟩)
          (mem_inter.mpr ⟨h.2, mem_insert_self _ _⟩)
      have hdisjT : Disjoint (K₁ ∩ T) (K₂ ∩ T) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => Finset.disjoint_left.mp hdisj
          (mem_inter.mpr ⟨(mem_inter.mp hv1).1, mem_insert_of_mem (mem_inter.mp hv1).2⟩)
          (mem_inter.mpr ⟨(mem_inter.mp hv2).1, mem_insert_of_mem (mem_inter.mp hv2).2⟩)
      rcases hnotboth with hv1 | hv2
      · left
        refine ⟨K₁, K₂, hdisjT, fun v hv => ?_, fun v hv => ?_, hA1, hB2⟩
        · have hne : v ≠ v₀ := fun h => hv1 (h ▸ hv)
          simpa [lift, hne] using hK1 v hv
        · by_cases hvv : v = v₀
          · subst hvv; simp [hv₀, lift]
          · by_cases hvT : v ∈ T <;> simpa [hvT, lift, hvv] using hK2 v hv
      · right
        refine ⟨K₁, K₂, hdisjT, hK1, fun v hv => ?_, hA1, hB2⟩
        have hne : v ≠ v₀ := fun h => hv2 (h ▸ hv)
        by_cases hvT : v ∈ T <;> simpa [hvT, lift, hne] using hK2 v hv
    have hq0 := (hp v₀).1
    have hq1 : 0 ≤ 1 - p v₀ := sub_nonneg.mpr (hp v₀).2
    have hL_le : ∑ b₁ : Bool, ∑ b₂ : Bool,
        (if DisjOn (insert v₀ T) A B (lift b₁ ω₁') (lift b₂ ω₂') then
          (if b₁ then p v₀ else 1 - p v₀) * (if b₂ then p v₀ else 1 - p v₀) else 0) ≤
        p v₀ * (if P01 ∨ P10 then 1 else 0) + (1 - p v₀) * (if P00 then 1 else 0) := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have ha : (if DisjOn (insert v₀ T) A B (lift true ω₁') (lift true ω₂') then p v₀ * p v₀ else 0) +
          (if DisjOn (insert v₀ T) A B (lift true ω₁') (lift false ω₂') then p v₀ * (1 - p v₀) else 0) ≤
          p v₀ * (if P01 ∨ P10 then 1 else 0) := by
        by_cases h1 : P01 ∨ P10
        · rw [if_pos h1, mul_one]
          have h1a : (if DisjOn (insert v₀ T) A B (lift true ω₁') (lift true ω₂') then p v₀ * p v₀ else 0) ≤
              p v₀ * p v₀ := by split_ifs <;> [exact le_rfl; exact mul_nonneg hq0 hq0]
          have h1b : (if DisjOn (insert v₀ T) A B (lift true ω₁') (lift false ω₂') then p v₀ * (1 - p v₀) else 0) ≤
              p v₀ * (1 - p v₀) := by split_ifs <;> [exact le_rfl; exact mul_nonneg hq0 hq1]
          linarith
        · rw [if_neg h1, mul_zero, if_neg (fun hx => h1 (htrue true hx)),
            if_neg (fun hx => h1 (htrue false hx)), add_zero]
      have hb : (if DisjOn (insert v₀ T) A B (lift false ω₁') (lift true ω₂') then (1 - p v₀) * p v₀ else 0) +
          (if DisjOn (insert v₀ T) A B (lift false ω₁') (lift false ω₂') then (1 - p v₀) * (1 - p v₀) else 0) ≤
          (1 - p v₀) * (if P00 then 1 else 0) := by
        by_cases h0 : P00
        · rw [if_pos h0, mul_one]
          have h0a : (if DisjOn (insert v₀ T) A B (lift false ω₁') (lift true ω₂') then (1 - p v₀) * p v₀ else 0) ≤
              (1 - p v₀) * p v₀ := by split_ifs <;> [exact le_rfl; exact mul_nonneg hq1 hq0]
          have h0b : (if DisjOn (insert v₀ T) A B (lift false ω₁') (lift false ω₂') then (1 - p v₀) * (1 - p v₀) else 0) ≤
              (1 - p v₀) * (1 - p v₀) := by split_ifs <;> [exact le_rfl; exact mul_nonneg hq1 hq1]
          linarith
        · rw [if_neg h0, mul_zero, if_neg (fun hx => h0 (hfalse true hx)),
            if_neg (fun hx => h0 (hfalse false hx)), add_zero]
      linarith
    refine le_trans hL_le ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    change p v₀ * (if P01 ∨ P10 then 1 else 0) + (1 - p v₀) * (if P00 then 1 else 0) ≤
      (if P11 then p v₀ * p v₀ else 0) + (if P10 then p v₀ * (1 - p v₀) else 0) +
      ((if P01 then (1 - p v₀) * p v₀ else 0) + (if P00 then (1 - p v₀) * (1 - p v₀) else 0))
    by_cases h00 : P00
    · have h01 : P01 := hmono false false false true (fun h => h) (fun h => by cases h) h00
      have h10 : P10 := hmono false false true false (fun h => by cases h) (fun h => h) h00
      have h11 : P11 := hmono false false true true (fun h => by cases h) (fun h => by cases h) h00
      simp only [h00, h01, h10, h11, or_self, ↓reduceIte]; linarith
    · by_cases h01 : P01
      · have h11 : P11 := hmono false true true true (fun h => by cases h) (fun h => h) h01
        by_cases h10 : P10
        · simp only [h00, h01, h10, h11, or_self, ↓reduceIte]
          nlinarith
        · simp only [h00, h01, h10, h11, true_or, ↓reduceIte]; linarith
      · by_cases h10 : P10
        · have h11 : P11 := hmono true false true true (fun h => h) (fun h => by cases h) h10
          simp only [h00, h01, h10, h11, or_true, ↓reduceIte]; linarith
        · simp only [h00, h01, h10, or_self, ↓reduceIte, mul_zero, add_zero]
          split_ifs <;> [exact mul_nonneg hq0 hq0; exact le_rfl]
  have hind : ∀ T : Finset V, E T ≤ E ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | @insert v₀ T hv₀ ih => exact le_trans (hstep v₀ T hv₀) ih
  rw [← hE_univ, ← hE_empty]
  exact hind Finset.univ
private lemma hasDerivAt_prob_subset (p₀ : V → ℝ) (S : Finset V) (A : (V → Bool) → Prop)
    (hA : Increasing A) (t : ℝ) :
    let pt : ℝ → V → ℝ := fun r v => if v ∈ S then r else p₀ v
    HasDerivAt (fun r => prob (pt r) A) (∑ v ∈ S, prob (pt t) (Pivotal A v)) t := by
  intro pt
  have hwt_deriv : ∀ ω : V → Bool,
      HasDerivAt (fun r => wt (pt r) ω)
        (∑ v ∈ S, (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u) t := by
    intro ω
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset V))
      (f := fun v r => if ω v then pt r v else 1 - pt r v)
      (f' := fun v => if v ∈ S then (if ω v then (1 : ℝ) else -1) else 0)
      (x := t) (fun v _ => by
        by_cases hv : v ∈ S
        · cases hω : ω v
          · simp only [hv, ↓reduceIte, pt, Bool.false_eq_true]
            exact (hasDerivAt_id t).const_sub (1 : ℝ)
          · simp only [hv, ↓reduceIte, pt]
            exact hasDerivAt_id t
        · simp only [hv, ↓reduceIte, pt]
          exact hasDerivAt_const t _)
    have hprod' : HasDerivAt (fun r => wt (pt r) ω)
        (∑ i : V, (∏ j ∈ Finset.univ.erase i, if ω j then pt t j else 1 - pt t j) *
          (if i ∈ S then if ω i then (1 : ℝ) else -1 else 0)) t := by
      have h1 : (fun r => wt (pt r) ω) = (∏ i : V, fun r => if ω i then pt r i else 1 - pt r i) := by
        funext r; simp [wt, Finset.prod_apply]
      rw [h1]
      simpa only [smul_eq_mul] using hprod
    convert hprod' using 1
    symm
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv => by simp [hv, mul_comm]
    · intro v _ hv; simp [hv]
  have hprob_deriv : HasDerivAt (fun r => prob (pt r) A)
      (∑ ω : V → Bool, if A ω then
        ∑ v ∈ S, (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) t := by
    unfold prob
    refine HasDerivAt.fun_sum fun ω _ => ?_
    by_cases h : A ω
    · simp only [if_pos h]; exact hwt_deriv ω
    · simp only [if_neg h]; exact hasDerivAt_const t 0
  convert hprob_deriv using 1
  have hswap' : (∑ ω : V → Bool, if A ω then
      ∑ v ∈ S, (if ω v then (1 : ℝ) else -1) *
        ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) =
      ∑ v ∈ S, ∑ ω : V → Bool,
        (if A ω then (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) := by
    trans (∑ ω : V → Bool, ∑ v ∈ S,
      if A ω then (if ω v then (1 : ℝ) else -1) *
        ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0)
    · refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    · exact Finset.sum_comm
  rw [hswap']
  refine Finset.sum_congr rfl fun v _ => ?_
  let U' := {u : V // u ≠ v}
  let lift : Bool → (U' → Bool) → (V → Bool) := fun b ω' u => if h : u = v then b else ω' ⟨u, h⟩
  let e : (V → Bool) ≃ Bool × (U' → Bool) :=
    { toFun := fun ω => (ω v, fun u => ω u.val)
      invFun := fun x => lift x.1 x.2
      left_inv := fun ω => by funext u; by_cases h : u = v <;> simp [lift, h]
      right_inv := fun ⟨b, ω'⟩ => by
        ext
        · simp [lift]
        · rename_i u; simp [lift, u.property] }
  have hprod_eq : ∀ b ω',
      (∏ u ∈ Finset.univ.erase v, if lift b ω' u then pt t u else 1 - pt t u) =
      wt (fun u : U' => pt t u.val) ω' := by
    intro b ω'
    unfold wt
    refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, by simp⟩)
      (fun u hu => by simp [lift, (Finset.mem_erase.mp hu).1])
  have hupd : ∀ b₁ b₂ ω', Function.update (lift b₁ ω') v b₂ = lift b₂ ω' := by
    intro b₁ b₂ ω'; funext u; by_cases h : u = v <;> simp [lift, h]
  rw [prob_split (pt t) v (Pivotal A v)]
  have hL : ∀ b : Bool,
      prob (fun u : U' => pt t u.val) (fun ω' => Pivotal A v (lift b ω')) =
      prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) := by
    intro b; refine prob_congr fun ω' => ?_; unfold Pivotal; rw [hupd, hupd]
  rw [hL true, hL false]
  have hLsum : pt t v * prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) +
      (1 - pt t v) * prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) =
      prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) := by ring
  rw [hLsum]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  unfold prob
  dsimp only [U']
  refine Finset.sum_congr (by ext; simp) fun ω' _ => ?_
  rw [Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [hprod_eq true ω', hprod_eq false ω']
  have ht_v : lift true ω' v = true := by simp [lift]
  have hf_v : lift false ω' v = false := by simp [lift]
  simp only [ht_v, hf_v]
  by_cases h1 : A (lift true ω') <;> by_cases h0 : A (lift false ω')
  · simp [h1, h0]
  · simp [h1, h0, wt]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exfalso
    exact h1 (hA (lift false ω') (lift true ω') (fun u hu => by
      by_cases h : u = v
      · simp [lift, h] at hu
      · simp [lift, h] at hu ⊢; exact hu) h0)
  · simp [h1, h0]
private lemma prob_closed_and_pivotal (p : V → ℝ) (A : (V → Bool) → Prop) (v : V) :
    prob p (fun ω => ω v = false ∧ Pivotal A v ω) = (1 - p v) * prob p (Pivotal A v) := by
  have h1 : DependsOn {v} (fun ω : V → Bool => ω v = false) := by
    intro ω₁ ω₂ h; dsimp only; rw [h v (mem_singleton_self v)]
  have h2 : DependsOn (Finset.univ.erase v) (Pivotal A v) := by
    intro ω₁ ω₂ h
    have heq : ∀ b : Bool, Function.update ω₁ v b = Function.update ω₂ v b := by
      intro b; funext u
      by_cases huv : u = v
      · simp [huv]
      · simp [huv, h u (mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)]
    unfold Pivotal; rw [heq true, heq false]
  have hdisj : Disjoint ({v} : Finset V) (Finset.univ.erase v) := by simp
  rw [prob_indep_of_support hdisj h1 h2]
  congr 1
  rw [prob_split p v (fun ω => ω v = false)]
  simp [prob_true, prob_false]
private lemma hasDerivAt_prob_linear (p₀ d : V → ℝ) (A : (V → Bool) → Prop)
    (hA : Increasing A) (t : ℝ) :
    HasDerivAt (fun r => prob (fun v => p₀ v + r * d v) A)
      (∑ v : V, d v * prob (fun v => p₀ v + t * d v) (Pivotal A v)) t := by
  let pt : ℝ → V → ℝ := fun r v => p₀ v + r * d v
  have hwt_deriv : ∀ ω : V → Bool,
      HasDerivAt (fun r => wt (pt r) ω)
        (∑ v : V, d v * (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u) t := by
    intro ω
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset V))
      (f := fun v r => if ω v then pt r v else 1 - pt r v)
      (f' := fun v => d v * (if ω v then (1 : ℝ) else -1))
      (x := t) (fun v _ => by
        have hlin : HasDerivAt (fun r => p₀ v + r * d v) (d v) t := by
          have h1 := ((hasDerivAt_id t).mul_const (d v)).const_add (p₀ v)
          simpa using h1
        cases hω : ω v
        · simp only [Bool.false_eq_true, ↓reduceIte, pt]
          have h2 := hlin.const_sub (1 : ℝ)
          simpa using h2
        · simp only [↓reduceIte, pt]
          simpa using hlin)
    have hprod' : HasDerivAt (fun r => wt (pt r) ω)
        (∑ i : V, (∏ j ∈ Finset.univ.erase i, if ω j then pt t j else 1 - pt t j) *
          (d i * (if ω i then (1 : ℝ) else -1))) t := by
      have h1 : (fun r => wt (pt r) ω) = (∏ i : V, fun r => if ω i then pt r i else 1 - pt r i) := by
        funext r; simp [wt, Finset.prod_apply]
      rw [h1]
      simpa only [smul_eq_mul] using hprod
    refine hprod'.congr_deriv ?_
    refine Finset.sum_congr rfl fun v _ => by ring
  have hprob_deriv : HasDerivAt (fun r => prob (pt r) A)
      (∑ ω : V → Bool, if A ω then
        ∑ v : V, d v * (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) t := by
    unfold prob
    refine HasDerivAt.fun_sum fun ω _ => ?_
    by_cases h : A ω
    · simp only [if_pos h]; exact hwt_deriv ω
    · simp only [if_neg h]; exact hasDerivAt_const t 0
  refine hprob_deriv.congr_deriv ?_
  have hswap' : (∑ ω : V → Bool, if A ω then
      ∑ v : V, d v * (if ω v then (1 : ℝ) else -1) *
        ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) =
      ∑ v : V, d v * ∑ ω : V → Bool,
        (if A ω then (if ω v then (1 : ℝ) else -1) *
          ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u else 0) := by
    trans (∑ ω : V → Bool, ∑ v : V,
      if A ω then d v * ((if ω v then (1 : ℝ) else -1) *
        ∏ u ∈ Finset.univ.erase v, if ω u then pt t u else 1 - pt t u) else 0)
    · refine Finset.sum_congr rfl fun ω _ => by
        by_cases h : A ω
        · simp only [if_pos h]; refine Finset.sum_congr rfl fun v _ => by ring
        · simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hswap']
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  let U' := {u : V // u ≠ v}
  let lift : Bool → (U' → Bool) → (V → Bool) := fun b ω' u => if h : u = v then b else ω' ⟨u, h⟩
  let e : (V → Bool) ≃ Bool × (U' → Bool) :=
    { toFun := fun ω => (ω v, fun u => ω u.val)
      invFun := fun x => lift x.1 x.2
      left_inv := fun ω => by funext u; by_cases h : u = v <;> simp [lift, h]
      right_inv := fun ⟨b, ω'⟩ => by
        ext
        · simp [lift]
        · rename_i u; simp [lift, u.property] }
  have hprod_eq : ∀ b ω',
      (∏ u ∈ Finset.univ.erase v, if lift b ω' u then pt t u else 1 - pt t u) =
      wt (fun u : U' => pt t u.val) ω' := by
    intro b ω'
    unfold wt
    refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, by simp⟩)
      (fun u hu => by simp [lift, (Finset.mem_erase.mp hu).1])
  have hupd : ∀ b₁ b₂ ω', Function.update (lift b₁ ω') v b₂ = lift b₂ ω' := by
    intro b₁ b₂ ω'; funext u; by_cases h : u = v <;> simp [lift, h]
  rw [prob_split (pt t) v (Pivotal A v)]
  have hL : ∀ b : Bool,
      prob (fun u : U' => pt t u.val) (fun ω' => Pivotal A v (lift b ω')) =
      prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) := by
    intro b; refine prob_congr fun ω' => ?_; unfold Pivotal; rw [hupd, hupd]
  rw [hL true, hL false]
  have hLsum : pt t v * prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) +
      (1 - pt t v) * prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) =
      prob (fun u : U' => pt t u.val) (fun ω' => A (lift true ω') ∧ ¬ A (lift false ω')) := by ring
  rw [hLsum]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  unfold prob
  dsimp only [U']
  refine Finset.sum_congr (by ext; simp) fun ω' _ => ?_
  rw [Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [hprod_eq true ω', hprod_eq false ω']
  have ht_v : lift true ω' v = true := by simp [lift]
  have hf_v : lift false ω' v = false := by simp [lift]
  simp only [ht_v, hf_v]
  by_cases h1 : A (lift true ω') <;> by_cases h0 : A (lift false ω')
  · simp [h1, h0]
  · simp [h1, h0, wt]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exfalso
    exact h1 (hA (lift false ω') (lift true ω') (fun u hu => by
      by_cases h : u = v
      · simp [lift, h] at hu
      · simp [lift, h] at hu ⊢; exact hu) h0)
  · simp [h1, h0]
private lemma prob_union_disjoint (p : V → ℝ) {A B : (V → Bool) → Prop}
    (hdisj : ∀ ω, ¬ (A ω ∧ B ω)) :
    prob p (fun ω => A ω ∨ B ω) = prob p A + prob p B := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω
  · exact absurd ⟨hA, hB⟩ (hdisj ω)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]
private lemma prob_exists_finset_eq_sum {ι : Type*} (I : Finset ι) (p : V → ℝ)
    (A : ι → (V → Bool) → Prop)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ ω, ¬ (A i ω ∧ A j ω)) :
    prob p (fun ω => ∃ i ∈ I, A i ω) = ∑ i ∈ I, prob p (A i) := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hex : ∃ i ∈ I, A i ω
  · rcases hex with ⟨i₀, hi₀, hAi₀⟩
    rw [if_pos ⟨i₀, hi₀, hAi₀⟩]
    symm
    rw [Finset.sum_eq_single i₀]
    · exact if_pos hAi₀
    · intro j hj hne
      exact if_neg fun hAj => hdisj i₀ hi₀ j hj (Ne.symm hne) ω ⟨hAi₀, hAj⟩
    · intro hnot; exact absurd hi₀ hnot
  · rw [if_neg hex]
    symm
    refine Finset.sum_eq_zero fun i hi => if_neg fun hAi => hex ⟨i, hi, hAi⟩
end FiniteBernoulli
namespace DCTSharpness
noncomputable section
abbrev Z2 := ℤ × ℤ
private def adjZ2 (u v : Z2) : Prop :=
  (u.1 = v.1 ∧ |u.2 - v.2| = 1) ∨ (u.2 = v.2 ∧ |u.1 - v.1| = 1)
private lemma adjZ2_symm {u v : Z2} (h : adjZ2 u v) : adjZ2 v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩
  · right; exact ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩
private lemma adjZ2_irrefl (u : Z2) : ¬ adjZ2 u u := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h
private lemma adjZ2_add (u v w : Z2) : adjZ2 (u + w) (v + w) ↔ adjZ2 u v := by
  simp only [adjZ2, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · left; exact ⟨by omega, h2⟩
  · right; exact ⟨by omega, h2⟩
  · left; exact ⟨by omega, h2⟩
  · right; exact ⟨by omega, h2⟩
private def adjZ2Nbrs (u : Z2) : Finset Z2 :=
  {(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)}
private lemma mem_adjZ2Nbrs {u v : Z2} : v ∈ adjZ2Nbrs u ↔ adjZ2 u v := by
  simp only [adjZ2Nbrs, Finset.mem_insert, Finset.mem_singleton, adjZ2, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; refine ⟨h2.symm, ?_⟩; rw [h1]; norm_num
    · right; refine ⟨h2.symm, ?_⟩; rw [h1]; norm_num
    · left; refine ⟨h1.symm, ?_⟩; rw [h2]; norm_num
    · left; refine ⟨h1.symm, ?_⟩; rw [h2]; norm_num
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
      · right; right; right; exact ⟨h1.symm, by omega⟩
      · right; right; left; exact ⟨h1.symm, by omega⟩
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
      · right; left; exact ⟨by omega, h1.symm⟩
      · left; exact ⟨by omega, h1.symm⟩
private def lInf (u : Z2) : ℤ := max |u.1| |u.2|
private lemma lInf_nonneg (u : Z2) : 0 ≤ lInf u :=
  le_trans (abs_nonneg u.1) (le_max_left _ _)
private lemma lInf_zero : lInf (0, 0) = 0 := by simp [lInf]
private lemma lInf_sub_self (u : Z2) : lInf (u - u) = 0 := by simp [lInf]
private lemma lInf_add_le (u v : Z2) : lInf (u + v) ≤ lInf u + lInf v := by
  unfold lInf
  simp only [Prod.fst_add, Prod.snd_add, max_le_iff]
  constructor
  · exact le_trans (abs_add_le u.1 v.1) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (abs_add_le u.2 v.2) (add_le_add (le_max_right _ _) (le_max_right _ _))
private lemma lInf_sub_comm (u v : Z2) : lInf (u - v) = lInf (v - u) := by
  unfold lInf
  simp only [Prod.fst_sub, Prod.snd_sub, abs_sub_comm]
private lemma lInf_sub_le_of_adjZ2 {u v : Z2} (h : adjZ2 u v) : lInf (u - v) ≤ 1 := by
  unfold lInf
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
private lemma lInf_step_adjZ2 {u v w : Z2} (h : adjZ2 u v) :
    lInf (v - w) ≤ lInf (u - w) + 1 := by
  have heq : v - w = (u - w) + (v - u) := by ext <;> simp
  rw [heq]
  linarith [lInf_add_le (u - w) (v - u), lInf_sub_le_of_adjZ2 (adjZ2_symm h)]
private def box (n : ℕ) : Finset Z2 :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
private lemma mem_box {n : ℕ} {u : Z2} : u ∈ box n ↔ lInf u ≤ (n : ℤ) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, lInf, max_le_iff, abs_le]
private lemma zero_mem_box (n : ℕ) : ((0 : ℤ), (0 : ℤ)) ∈ box n := by
  rw [mem_box, lInf_zero]; exact Nat.cast_nonneg n
private lemma box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro u hu
  rw [mem_box] at hu ⊢
  exact le_trans hu (Nat.cast_le.mpr h)
private def bdyBox (n : ℕ) : Finset Z2 :=
  (box n).filter (fun u => lInf u = (n : ℤ))
private lemma mem_bdyBox {n : ℕ} {u : Z2} : u ∈ bdyBox n ↔ lInf u = (n : ℤ) := by
  simp only [bdyBox, Finset.mem_filter, mem_box]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩
private def extBdy (S : Finset Z2) : Finset Z2 :=
  (S.biUnion adjZ2Nbrs).filter (fun x => x ∉ S)
private lemma mem_extBdy {S : Finset Z2} {x : Z2} :
    x ∈ extBdy S ↔ x ∉ S ∧ ∃ u ∈ S, adjZ2 u x := by
  simp only [extBdy, Finset.mem_filter, Finset.mem_biUnion, mem_adjZ2Nbrs]
  tauto
private lemma extBdy_subset_box {S : Finset Z2} {L : ℕ} (hS : S ⊆ box L) :
    extBdy S ⊆ box (L + 1) := by
  intro x hx
  rcases mem_extBdy.mp hx with ⟨_, u, huS, hadj⟩
  have huL : lInf u ≤ (L : ℤ) := mem_box.mp (hS huS)
  rw [mem_box]
  have hstep : lInf (x - (0, 0)) ≤ lInf (u - (0, 0)) + 1 := lInf_step_adjZ2 hadj
  have hsub0 : ∀ z : Z2, z - ((0 : ℤ), (0 : ℤ)) = z := fun z => by ext <;> simp
  rw [hsub0, hsub0] at hstep
  push_cast
  linarith
private def extOf (W : Finset Z2) (ω : ↥W → Bool) : Z2 → Bool :=
  fun x => if h : x ∈ W then ω ⟨x, h⟩ else false
private lemma extOf_mem {W : Finset Z2} (ω : ↥W → Bool) {x : Z2} (hx : x ∈ W) :
    extOf W ω x = ω ⟨x, hx⟩ := dif_pos hx
private def DependsOnZ2 (S : Finset Z2) (A : (Z2 → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : Z2 → Bool, (∀ x ∈ S, ω₁ x = ω₂ x) → (A ω₁ ↔ A ω₂)
private def IncreasingZ2 (A : (Z2 → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : Z2 → Bool, (∀ x, ω₁ x = true → ω₂ x = true) → A ω₁ → A ω₂
private def probZ2 (W : Finset Z2) (p : Z2 → ℝ) (A : (Z2 → Bool) → Prop) : ℝ :=
  prob (fun x : ↥W => p x.val) (fun ω => A (extOf W ω))
private lemma probZ2_congr {W : Finset Z2} {p : Z2 → ℝ} {A B : (Z2 → Bool) → Prop}
    (h : ∀ ω : ↥W → Bool, A (extOf W ω) ↔ B (extOf W ω)) :
    probZ2 W p A = probZ2 W p B := prob_congr h
private lemma probZ2_restrict {S W : Finset Z2} (hSW : S ⊆ W) (p : Z2 → ℝ)
    {A : (Z2 → Bool) → Prop} (hA : DependsOnZ2 S A) :
    probZ2 W p A = probZ2 S p A := by
  unfold probZ2
  let e : (↥W → Bool) ≃ (↥S → Bool) × (↥(W \ S) → Bool) :=
    { toFun := fun ω => (fun x => ω ⟨x.val, hSW x.property⟩,
                         fun x => ω ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
      invFun := fun ⟨ω₁, ω₂⟩ x =>
        if h : x.val ∈ S then ω₁ ⟨x.val, h⟩
        else ω₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
      left_inv := fun ω => by
        funext x
        by_cases h : x.val ∈ S <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by
        ext x
        · simp [x.property]
        · have hx : x.val ∉ S := (Finset.mem_sdiff.mp x.property).2
          simp [hx] }
  unfold prob
  dsimp only
  trans (∑ x : (↥S → Bool) × (↥(W \ S) → Bool),
      if A (extOf W (e.symm x)) then wt (fun y : ↥W => p y.val) (e.symm x) else 0)
  · refine Finset.sum_bij (fun ω _ => e ω) (fun _ _ => by simp)
      (fun ω₁ _ ω₂ _ h => e.injective h)
      (fun x _ => ⟨e.symm x, by simp, e.apply_symm_apply x⟩)
      (fun ω _ => by rw [e.symm_apply_apply])
  rw [Fintype.sum_prod_type]
  have hwt : ∀ ω₁ ω₂,
      wt (fun x : ↥W => p x.val) (e.symm (ω₁, ω₂)) =
      wt (fun x : ↥S => p x.val) ω₁ * wt (fun x : ↥(W \ S) => p x.val) ω₂ := by
    intro ω₁ ω₂
    unfold wt
    let s1 : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∈ S)
    let s2 : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∉ S)
    have hunion : Finset.univ = s1 ∪ s2 := by
      ext x; simp [s1, s2, em]
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [s1, s2, Finset.mem_filter] at hx1 hx2; exact hx2.2 hx1.2
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → Z2) h))
        (fun x _ => ⟨⟨x.val, hSW x.property⟩, by simp [s1, x.property], rfl⟩)
        (fun x hx => by
          have hxS : x.val ∈ S := (Finset.mem_filter.mp hx).2
          simp [e, hxS])
    · refine Finset.prod_bij (fun x hx => ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(W \ S) → Z2) h))
        (fun x _ => ⟨⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩,
          by simp [s2, (Finset.mem_sdiff.mp x.property).2], rfl⟩)
        (fun x hx => by
          have hxS : x.val ∉ S := (Finset.mem_filter.mp hx).2
          simp [e, hxS])
  have hAeq : ∀ ω₁ ω₂, A (extOf W (e.symm (ω₁, ω₂))) ↔ A (extOf S ω₁) := by
    intro ω₁ ω₂
    refine hA _ _ fun x hx => ?_
    rw [extOf_mem _ (hSW hx), extOf_mem _ hx]
    simp [e, hx]
  have hsum_one : ∑ ω₂ : ↥(W \ S) → Bool, wt (fun x : ↥(W \ S) => p x.val) ω₂ = 1 := by
    rw [← sum_wt_eq_one (V := ↥(W \ S)) (fun x : ↥(W \ S) => p x.val)]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  refine Finset.sum_congr (by ext; simp) fun ω₁ _ => ?_
  by_cases h1 : A (extOf S ω₁)
  · rw [if_pos h1]
    have : ∑ ω₂ : ↥(W \ S) → Bool,
        (if A (extOf W (e.symm (ω₁, ω₂))) then wt (fun x : ↥W => p x.val) (e.symm (ω₁, ω₂)) else 0) =
        ∑ ω₂ : ↥(W \ S) → Bool, wt (fun x : ↥S => p x.val) ω₁ * wt (fun x : ↥(W \ S) => p x.val) ω₂ := by
      refine Finset.sum_congr rfl fun ω₂ _ => by rw [if_pos ((hAeq ω₁ ω₂).mpr h1), hwt]
    rw [this, ← Finset.mul_sum, hsum_one, mul_one]
  · rw [if_neg h1]
    refine Finset.sum_eq_zero fun ω₂ _ => if_neg fun h => h1 ((hAeq ω₁ ω₂).mp h)
private lemma probZ2_map {W₁ W₂ : Finset Z2} (f : Z2 → Z2) (g : Z2 → Z2)
    (hfg : ∀ x ∈ W₂, f (g x) = x) (hgf : ∀ x ∈ W₁, g (f x) = x)
    (hf : ∀ x ∈ W₁, f x ∈ W₂) (hg : ∀ x ∈ W₂, g x ∈ W₁)
    (p : Z2 → ℝ) (A : (Z2 → Bool) → Prop) (hA : DependsOnZ2 W₂ A) :
    probZ2 W₁ (fun x => p (f x)) (fun ω => A (fun y => ω (g y))) = probZ2 W₂ p A := by
  unfold probZ2
  let e : ↥W₁ ≃ ↥W₂ :=
    { toFun := fun x => ⟨f x.val, hf x.val x.property⟩
      invFun := fun y => ⟨g y.val, hg y.val y.property⟩
      left_inv := fun x => Subtype.ext (hgf x.val x.property)
      right_inv := fun y => Subtype.ext (hfg y.val y.property) }
  rw [prob_equiv e (fun y : ↥W₂ => p y.val) (fun ω => A (extOf W₂ ω))]
  refine prob_congr fun ω => ?_
  refine hA _ _ fun y hy => ?_
  have hgy : g y ∈ W₁ := hg y hy
  rw [extOf_mem _ hgy, extOf_mem _ hy]
  simp [e]
private def IsOpenPath (E : Z2 → Z2 → Prop) (V : Finset Z2) (ω : Z2 → Bool) (c : Bool)
    (P : List Z2) : Prop :=
  P ≠ [] ∧ (∀ x ∈ P, x ∈ V ∧ ω x = c) ∧ P.IsChain E
private def ConnIn (E : Z2 → Z2 → Prop) (V : Finset Z2) (ω : Z2 → Bool) (c : Bool)
    (u v : Z2) : Prop :=
  ∃ P : List Z2, P.head? = some u ∧ P.getLast? = some v ∧
    (∀ x ∈ P, x ∈ V ∧ ω x = c) ∧ P.IsChain E
private lemma connIn_refl {E : Z2 → Z2 → Prop} {V : Finset Z2} {ω : Z2 → Bool} {c : Bool}
    {u : Z2} (hu : u ∈ V) (hω : ω u = c) : ConnIn E V ω c u u :=
  ⟨[u], rfl, rfl, by simp [hu, hω], List.isChain_singleton u⟩
private lemma connIn_symm {E : Z2 → Z2 → Prop} (hEsym : ∀ a b, E a b → E b a)
    {V : Finset Z2} {ω : Z2 → Bool} {c : Bool} {u v : Z2} (h : ConnIn E V ω c u v) :
    ConnIn E V ω c v u := by
  rcases h with ⟨P, hhead, hlast, hmem, hchain⟩
  refine ⟨P.reverse, ?_, ?_, ?_, ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]
  · intro x hx; exact hmem x (List.mem_reverse.mp hx)
  · exact List.isChain_reverse.mpr (hchain.imp hEsym)
private lemma connIn_trans {E : Z2 → Z2 → Prop} {V : Finset Z2} {ω : Z2 → Bool} {c : Bool}
    {u v w : Z2} (h1 : ConnIn E V ω c u v) (h2 : ConnIn E V ω c v w) :
    ConnIn E V ω c u w := by
  rcases h1 with ⟨P, hPh, hPl, hPm, hPc⟩
  rcases h2 with ⟨Q, hQh, hQl, hQm, hQc⟩
  cases Q with
  | nil => simp at hQh
  | cons q Q' =>
    simp only [List.head?_cons, Option.some.injEq] at hQh
    subst hQh
    refine ⟨P ++ Q', ?_, ?_, ?_, ?_⟩
    · have hPne : P ≠ [] := by intro h; simp [h] at hPh
      rwa [List.head?_append_of_ne_nil _ hPne]
    · cases Q' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hQl
        subst hQl
        simpa using hPl
      | cons q2 Q'' =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hQl
    · intro x hx
      rcases List.mem_append.mp hx with hxP | hxQ'
      · exact hPm x hxP
      · exact hQm x (List.mem_cons_of_mem _ hxQ')
    · cases Q' with
      | nil => simpa using hPc
      | cons q2 Q'' =>
        rw [List.isChain_append]
        refine ⟨hPc, (List.isChain_cons_cons.mp hQc).2, ?_⟩
        intro a ha b hb
        rw [hPl] at ha; cases ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
        exact (List.isChain_cons_cons.mp hQc).1
private lemma connIn_step {E : Z2 → Z2 → Prop} {V : Finset Z2} {ω : Z2 → Bool} {c : Bool}
    {u v : Z2} (hu : u ∈ V) (hv : v ∈ V) (hωu : ω u = c) (hωv : ω v = c) (hE : E u v) :
    ConnIn E V ω c u v :=
  ⟨[u, v], rfl, rfl, by simp [hu, hv, hωu, hωv], by simp [hE]⟩
private lemma connIn_mono_V {E : Z2 → Z2 → Prop} {V₁ V₂ : Finset Z2} (hV : V₁ ⊆ V₂)
    {ω : Z2 → Bool} {c : Bool} {u v : Z2} (h : ConnIn E V₁ ω c u v) :
    ConnIn E V₂ ω c u v := by
  rcases h with ⟨P, h1, h2, h3, h4⟩
  exact ⟨P, h1, h2, fun x hx => ⟨hV (h3 x hx).1, (h3 x hx).2⟩, h4⟩
private lemma connIn_dependsOn {E : Z2 → Z2 → Prop} (V : Finset Z2) (c : Bool) (u v : Z2) :
    DependsOnZ2 V (fun ω => ConnIn E V ω c u v) := by
  intro ω₁ ω₂ h
  constructor
  · rintro ⟨P, h1, h2, h3, h4⟩
    exact ⟨P, h1, h2, fun x hx => ⟨(h3 x hx).1, by rw [← h x (h3 x hx).1]; exact (h3 x hx).2⟩, h4⟩
  · rintro ⟨P, h1, h2, h3, h4⟩
    exact ⟨P, h1, h2, fun x hx => ⟨(h3 x hx).1, by rw [h x (h3 x hx).1]; exact (h3 x hx).2⟩, h4⟩
private lemma connIn_increasing {E : Z2 → Z2 → Prop} (V : Finset Z2) (u v : Z2) :
    IncreasingZ2 (fun ω => ConnIn E V ω true u v) := by
  intro ω₁ ω₂ hle ⟨P, h1, h2, h3, h4⟩
  exact ⟨P, h1, h2, fun x hx => ⟨(h3 x hx).1, hle x (h3 x hx).2⟩, h4⟩
private lemma exists_nodup_path {E : Z2 → Z2 → Prop} {V : Finset Z2} {ω : Z2 → Bool} {c : Bool}
    {u v : Z2} (h : ConnIn E V ω c u v) :
    ∃ P : List Z2, P.Nodup ∧ P.head? = some u ∧ P.getLast? = some v ∧
      (∀ x ∈ P, x ∈ V ∧ ω x = c) ∧ P.IsChain E := by
  rcases h with ⟨P, hPh, hPl, hPm, hPc⟩
  suffices ∀ n (Q : List Z2), Q.length ≤ n → Q.head? = some u → Q.getLast? = some v →
      (∀ x ∈ Q, x ∈ V ∧ ω x = c) → Q.IsChain E →
      ∃ R : List Z2, R.Nodup ∧ R.head? = some u ∧ R.getLast? = some v ∧
        (∀ x ∈ R, x ∈ V ∧ ω x = c) ∧ R.IsChain E from
    this P.length P le_rfl hPh hPl hPm hPc
  intro n
  induction n with
  | zero =>
    intro Q hlen hQh
    have : Q = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [this] at hQh
  | succ n ih =>
    intro Q hlen hQh hQl hQm hQc
    by_cases hnd : Q.Nodup
    · exact ⟨Q, hnd, hQh, hQl, hQm, hQc⟩
    ·
      have hex : ∃ a L₁ L₂ L₃, Q = L₁ ++ a :: L₂ ++ a :: L₃ := by
        clear hlen hQh hQl hQm hQc ih
        induction Q with
        | nil => exact absurd List.nodup_nil hnd
        | cons x xs ihQ =>
          rw [List.nodup_cons] at hnd
          push Not at hnd
          by_cases hx : x ∈ xs
          · rcases List.append_of_mem hx with ⟨L₂, L₃, rfl⟩
            exact ⟨x, [], L₂, L₃, rfl⟩
          · rcases ihQ (hnd hx) with ⟨a, L₁, L₂, L₃, rfl⟩
            exact ⟨a, x :: L₁, L₂, L₃, rfl⟩
      rcases hex with ⟨a, L₁, L₂, L₃, rfl⟩
      let Q' := L₁ ++ a :: L₃
      have hlen' : Q'.length ≤ n := by
        have hlt : Q'.length < (L₁ ++ a :: L₂ ++ a :: L₃).length := by
          simp only [Q', List.length_append, List.length_cons]
          omega
        omega
      have hQ'h : Q'.head? = some u := by
        cases L₁ with
        | nil => simpa [Q'] using hQh
        | cons x xs => simpa [Q'] using hQh
      have hQ'l : Q'.getLast? = some v := by
        have h1 : (L₁ ++ a :: L₂ ++ a :: L₃) = (L₁ ++ a :: L₂) ++ (a :: L₃) := by simp [List.append_assoc]
        rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hQl
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        exact hQl
      have hQ'm : ∀ x ∈ Q', x ∈ V ∧ ω x = c := by
        intro x hx
        apply hQm x
        simp only [Q', List.mem_append, List.mem_cons] at hx ⊢
        tauto
      have hQ'c : Q'.IsChain E := by
        have h1 : L₁ ++ a :: L₂ ++ a :: L₃ = L₁ ++ (a :: L₂) ++ (a :: L₃) := by simp [List.append_assoc]
        rw [h1] at hQc
        have hc12 : (L₁ ++ a :: L₂).IsChain E := (List.isChain_append.mp hQc).1
        have hc3 : (a :: L₃).IsChain E := (List.isChain_append.mp hQc).2.1
        rw [List.isChain_append]
        refine ⟨(List.isChain_append.mp hc12).1, hc3, ?_⟩
        intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact (List.isChain_append.mp hc12).2.2 x hx a rfl
      exact ih Q' hlen' hQ'h hQ'l hQ'm hQ'c
private lemma path_first_exit {E : Z2 → Z2 → Prop} {P : List Z2} {S : Finset Z2}
    {u z : Z2} (hPh : P.head? = some u) (hPl : P.getLast? = some z)
    (huS : u ∈ S) (hzS : z ∉ S) (hPc : P.IsChain E) :
    ∃ (P₁ P₂ : List Z2) (a x : Z2),
      P = P₁ ++ x :: P₂ ∧
      P₁.head? = some u ∧ P₁.getLast? = some a ∧
      (∀ w ∈ P₁, w ∈ S) ∧ a ∈ S ∧ x ∉ S ∧ E a x ∧
      P₁.IsChain E ∧ (x :: P₂).IsChain E := by
  induction P generalizing u with
  | nil => simp at hPh
  | cons p ps ih =>
    simp only [List.head?_cons, Option.some.injEq] at hPh
    subst hPh
    cases ps with
    | nil =>
      simp at hPl; subst hPl; exact absurd huS hzS
    | cons q qs =>
      have hEq : E p q := (List.isChain_cons_cons.mp hPc).1
      have hcqs : (q :: qs).IsChain E := (List.isChain_cons_cons.mp hPc).2
      have hql : (q :: qs).getLast? = some z := by simpa using hPl
      by_cases hqS : q ∈ S
      · rcases ih rfl hql hqS hcqs with ⟨P₁, P₂, a, x, hPeq, hP1h, hP1l, hP1S, haS, hxS, hEax, hP1c, hP2c⟩
        have hP1ne : P₁ ≠ [] := by intro h; simp [h] at hP1h
        refine ⟨p :: P₁, P₂, a, x, ?_, rfl, ?_, ?_, haS, hxS, hEax, ?_, hP2c⟩
        · simp [hPeq]
        · rwa [List.getLast?_cons_of_ne_nil hP1ne]
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw1
          · exact huS
          · exact hP1S w hw1
        · cases P₁ with
          | nil => contradiction
          | cons p1 P1' =>
            simp only [List.head?_cons, Option.some.injEq] at hP1h; subst hP1h
            exact List.isChain_cons_cons.mpr ⟨hEq, hP1c⟩
      · exact ⟨[p], qs, p, q, rfl, rfl, rfl, by simp [huS], huS, hqS, hEq,
          List.isChain_singleton p, hcqs⟩
private lemma path_first_hit {E : Z2 → Z2 → Prop} {P : List Z2} {T : Z2 → Prop}
    {u z : Z2} (hPh : P.head? = some u) (hPl : P.getLast? = some z)
    (hzT : T z) (hPc : P.IsChain E) :
    ∃ (Q : List Z2) (w : Z2),
      Q <+: P ∧ Q.head? = some u ∧ Q.getLast? = some w ∧ T w ∧
      (∀ y ∈ Q, y ≠ w → ¬ T y) ∧ Q.IsChain E := by
  induction P generalizing u with
  | nil => simp at hPh
  | cons p ps ih =>
    simp only [List.head?_cons, Option.some.injEq] at hPh; subst hPh
    by_cases hpT : T p
    · exact ⟨[p], p, ⟨ps, rfl⟩, rfl, rfl, hpT, by simp, List.isChain_singleton p⟩
    · cases ps with
      | nil => simp at hPl; subst hPl; exact absurd hzT hpT
      | cons q qs =>
        have hEq : E p q := (List.isChain_cons_cons.mp hPc).1
        have hcqs : (q :: qs).IsChain E := (List.isChain_cons_cons.mp hPc).2
        have hql : (q :: qs).getLast? = some z := by simpa using hPl
        rcases ih rfl hql hcqs with ⟨Q, w, ⟨R, hQR⟩, hQh, hQl, hwT, hnotT, hQc⟩
        have hQne : Q ≠ [] := by intro h; simp [h] at hQh
        refine ⟨p :: Q, w, ⟨R, by simp [hQR]⟩, rfl, ?_, hwT, ?_, ?_⟩
        · rwa [List.getLast?_cons_of_ne_nil hQne]
        · intro y hy hne
          rcases List.mem_cons.mp hy with rfl | hyQ
          · exact hpT
          · exact hnotT y hyQ hne
        · cases Q with
          | nil => contradiction
          | cons q1 Q' =>
            simp only [List.head?_cons, Option.some.injEq] at hQh; subst hQh
            exact List.isChain_cons_cons.mpr ⟨hEq, hQc⟩
private def armBoxAt (x : Z2) (n : ℕ) (ω : Z2 → Bool) : Prop :=
  ∃ z ∈ (box n).image (· + x), lInf (z - x) = (n : ℤ) ∧
    ConnIn adjZ2 ((box n).image (· + x)) ω true x z
private def armBox (n : ℕ) (ω : Z2 → Bool) : Prop :=
  ∃ z ∈ bdyBox n, ConnIn adjZ2 (box n) ω true (0, 0) z
private def thetaZ2 (n : ℕ) (p : ℝ) : ℝ :=
  probZ2 (box n) (fun _ => p) (armBox n)
private def touchIn (S : Finset Z2) (x : Z2) (ω : Z2 → Bool) : Prop :=
  ∃ u ∈ S, adjZ2 u x ∧ ConnIn adjZ2 S ω true (0, 0) u
private def phi (p : ℝ) (S : Finset Z2) : ℝ :=
  ∑ x ∈ extBdy S, probZ2 S (fun _ => p) (touchIn S x)
private lemma touchIn_dependsOn' (S : Finset Z2) (x : Z2) :
    DependsOnZ2 S (touchIn S x) := by
  intro ω₁ ω₂ h
  unfold touchIn
  constructor
  · rintro ⟨u, huS, hadj, hconn⟩
    exact ⟨u, huS, hadj, (connIn_dependsOn S true (0, 0) u ω₁ ω₂ h).mp hconn⟩
  · rintro ⟨u, huS, hadj, hconn⟩
    exact ⟨u, huS, hadj, (connIn_dependsOn S true (0, 0) u ω₁ ω₂ h).mpr hconn⟩
private lemma touchIn_increasing (S : Finset Z2) (x : Z2) :
    IncreasingZ2 (touchIn S x) := by
  intro ω₁ ω₂ hle ⟨u, huS, hadj, hconn⟩
  exact ⟨u, huS, hadj, connIn_increasing S (0, 0) u ω₁ ω₂ hle hconn⟩
private lemma armBox_increasing (n : ℕ) : IncreasingZ2 (armBox n) := by
  intro ω₁ ω₂ hle ⟨z, hz, hconn⟩
  exact ⟨z, hz, connIn_increasing (box n) (0, 0) z ω₁ ω₂ hle hconn⟩
private lemma armBoxAt_dependsOn (x : Z2) (n : ℕ) :
    DependsOnZ2 ((box n).image (· + x)) (armBoxAt x n) := by
  intro ω₁ ω₂ h
  unfold armBoxAt
  constructor
  · rintro ⟨z, hz, hdist, hconn⟩
    exact ⟨z, hz, hdist, (connIn_dependsOn _ true x z ω₁ ω₂ h).mp hconn⟩
  · rintro ⟨z, hz, hdist, hconn⟩
    exact ⟨z, hz, hdist, (connIn_dependsOn _ true x z ω₁ ω₂ h).mpr hconn⟩
private lemma armBoxAt_increasing (x : Z2) (n : ℕ) : IncreasingZ2 (armBoxAt x n) := by
  intro ω₁ ω₂ hle ⟨z, hz, hdist, hconn⟩
  exact ⟨z, hz, hdist, connIn_increasing _ x z ω₁ ω₂ hle hconn⟩
private lemma probZ2_armBoxAt_eq_thetaZ2 (x : Z2) (n : ℕ) (p : ℝ) :
    probZ2 ((box n).image (· + x)) (fun _ => p) (armBoxAt x n) = thetaZ2 n p := by
  unfold thetaZ2
  symm
  have hmap := probZ2_map (W₁ := box n) (W₂ := (box n).image (· + x))
    (f := fun y => y + x) (g := fun y => y - x)
    (fun y _ => sub_add_cancel y x)
    (fun y _ => add_sub_cancel_right y x)
    (fun y hy => Finset.mem_image_of_mem _ hy)
    (fun y hy => by rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; simpa using hz)
    (fun _ => p) (armBoxAt x n) (armBoxAt_dependsOn x n)
  rw [← hmap]
  refine probZ2_congr fun ω => ?_
  constructor
  · rintro ⟨z, hz, ⟨P, hPh, hPl, hPm, hPc⟩⟩
    have hzbox : z ∈ box n := by rw [mem_box]; exact le_of_eq (mem_bdyBox.mp hz)
    refine ⟨z + x, Finset.mem_image_of_mem _ hzbox, ?_, ?_⟩
    · simp [mem_bdyBox.mp hz]
    · refine ⟨P.map (· + x), ?_, ?_, ?_, ?_⟩
      · simp [List.head?_map, hPh]
      · simp [List.getLast?_map, hPl]
      · intro w hw
        rcases List.mem_map.mp hw with ⟨y, hyP, rfl⟩
        refine ⟨Finset.mem_image_of_mem _ (hPm y hyP).1, ?_⟩
        simpa using (hPm y hyP).2
      · rw [List.isChain_map]
        exact hPc.imp fun a b hab => (adjZ2_add a b x).mpr hab
  · rintro ⟨z, hz, hdist, ⟨P, hPh, hPl, hPm, hPc⟩⟩
    refine ⟨z - x, mem_bdyBox.mpr hdist, ⟨P.map (· - x), ?_, ?_, ?_, ?_⟩⟩
    · simp only [List.head?_map, hPh, Option.map_some, sub_self]; rfl
    · simp [List.getLast?_map, hPl]
    · intro w hw
      rcases List.mem_map.mp hw with ⟨y, hyP, rfl⟩
      rcases Finset.mem_image.mp (hPm y hyP).1 with ⟨u, hu, rfl⟩
      refine ⟨by simpa using hu, (hPm (u + x) hyP).2⟩
    · rw [List.isChain_map]
      exact hPc.imp fun a b hab =>
        (adjZ2_add (a - x) (b - x) x).mp (by simpa [sub_add_cancel] using hab)
private lemma thetaZ2_step_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {S : Finset Z2} {L : ℕ}
    (h0S : ((0 : ℤ), (0 : ℤ)) ∈ S) (hSL : S ⊆ box L) {n : ℕ} (hn : L + 1 ≤ n) :
    thetaZ2 n p ≤ phi p S * thetaZ2 (n - (L + 1)) p := by
  let k := n - (L + 1)
  have hnk : n = k + (L + 1) := by omega
  have hS_box : S ⊆ box n := Finset.Subset.trans hSL (box_mono (by omega))
  have hx_box : ∀ x ∈ extBdy S, (box k).image (· + x) ⊆ box n := by
    intro x hx y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hxL : lInf x ≤ ((L + 1 : ℕ) : ℤ) := mem_box.mp (extBdy_subset_box hSL hx)
    have huK : lInf u ≤ (k : ℤ) := mem_box.mp hu
    rw [mem_box]
    have := lInf_add_le u x
    push_cast at hxL ⊢
    omega
  have hinc : ∀ ω : ↥(box n) → Bool, armBox n (extOf (box n) ω) →
      ∃ x ∈ extBdy S,
        DisjOcc (fun ω' : ↥(box n) → Bool => touchIn S x (extOf (box n) ω'))
                (fun ω' : ↥(box n) → Bool => armBoxAt x k (extOf (box n) ω')) ω := by
    intro ω ⟨z, hz, hconn⟩
    rcases exists_nodup_path hconn with ⟨P, hPnd, hPh, hPl, hPm, hPc⟩
    have hzS : z ∉ S := by
      intro hzS
      have h1 : lInf z ≤ (L : ℤ) := mem_box.mp (hSL hzS)
      have h2 : lInf z = (n : ℤ) := mem_bdyBox.mp hz
      omega
    rcases path_first_exit hPh hPl h0S hzS hPc with
      ⟨P₁, P₂, a, x, hPeq, hP1h, hP1l, hP1S, haS, hxS, hEax, hP1c, hP2c⟩
    have hxBdy : x ∈ extBdy S := mem_extBdy.mpr ⟨hxS, a, haS, hEax⟩
    have hP2l : (x :: P₂).getLast? = some z := by
      rw [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hPl
      exact hPl
    have hzx : (k : ℤ) ≤ lInf (z - x) := by
      have hxL : lInf x ≤ ((L + 1 : ℕ) : ℤ) := mem_box.mp (extBdy_subset_box hSL hxBdy)
      have hzn : lInf z = (n : ℤ) := mem_bdyBox.mp hz
      have htri : lInf z ≤ lInf (z - x) + lInf x := by
        have : z = (z - x) + x := by ext <;> simp
        conv_lhs => rw [this]
        exact lInf_add_le (z - x) x
      push_cast at hxL
      omega
    rcases path_first_hit (T := fun y => (k : ℤ) ≤ lInf (y - x)) rfl hP2l hzx hP2c with
      ⟨Q, w, hQpref, hQh, hQl, hwk, hQnot, hQc⟩
    have hQnd : Q.Nodup := by
      have hnd2 : (x :: P₂).Nodup := by rw [hPeq, List.nodup_append] at hPnd; exact hPnd.2.1
      exact hnd2.sublist hQpref.sublist
    have hwk_eq : lInf (w - x) = (k : ℤ) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hQ1 : Q = [x] := by
          cases Q with
          | nil => simp at hQh
          | cons q0 Q' =>
            simp only [List.head?_cons, Option.some.injEq] at hQh
            cases Q' with
            | nil => rw [hQh]
            | cons q1 Q'' =>
              have hne : q0 ≠ w := by
                intro heq; subst heq
                have hlast : (q1 :: Q'').getLast? = some q0 := by simpa using hQl
                exact (List.nodup_cons.mp hQnd).1 (List.mem_of_getLast? hlast)
              have hnotx := hQnot q0 List.mem_cons_self hne
              rw [hQh, hk0, lInf_sub_self] at hnotx
              simp at hnotx
        rw [hQ1] at hQl
        have hwx : w = x := (Option.some.inj hQl).symm
        rw [hwx, hk0, lInf_sub_self]; rfl
      · have hwx : w ≠ x := by
          intro heq; rw [heq, lInf_sub_self] at hwk; omega
        have hQlen : 2 ≤ Q.length := by
          cases Q with
          | nil => simp at hQh
          | cons q0 qs =>
            cases qs with
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hQh
              simp only [List.getLast?_singleton, Option.some.injEq] at hQl
              exact absurd (hQl.symm.trans hQh) hwx
            | cons _ _ => simp
        have hex_prev : ∃ prev ∈ Q, prev ≠ w ∧ adjZ2 prev w := by
          clear hQpref hwk hQnot hPeq hPnd hPh hPl hPm hPc hQh
          induction Q with
          | nil => simp at hQlen
          | cons q0 qs ihQ =>
            cases qs with
            | nil => simp at hQlen
            | cons q1 qs' =>
              cases qs' with
              | nil =>
                simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hQl
                subst hQl
                exact ⟨q0, List.mem_cons_self, fun heq => (List.nodup_cons.mp hQnd).1 (by simp [heq]),
                  (List.isChain_cons_cons.mp hQc).1⟩
              | cons q2 qs'' =>
                have hql' : (q1 :: q2 :: qs'').getLast? = some w := by simpa using hQl
                rcases ihQ hql' (List.isChain_cons_cons.mp hQc).2 (List.nodup_cons.mp hQnd).2 (by simp) with
                  ⟨prev, hpm, hpne, hpadj⟩
                exact ⟨prev, List.mem_cons_of_mem _ hpm, hpne, hpadj⟩
        rcases hex_prev with ⟨prev, hpm, hpne, hpadj⟩
        have hprev_lt : lInf (prev - x) < (k : ℤ) := by
          have := hQnot prev hpm hpne; omega
        have hstep := lInf_step_adjZ2 (w := x) hpadj
        omega
    have hQ_in_box : ∀ y ∈ Q, y ∈ (box k).image (· + x) := by
      intro y hy
      have hyle : lInf (y - x) ≤ (k : ℤ) := by
        by_cases hyw : y = w
        · subst hyw; exact le_of_eq hwk_eq
        · have := hQnot y hy hyw; omega
      exact Finset.mem_image.mpr ⟨y - x, mem_box.mpr hyle, sub_add_cancel y x⟩
    refine ⟨x, hxBdy, ?_⟩
    let K₁ : Finset ↥(box n) := Finset.univ.filter (fun v => v.val ∈ P₁)
    let K₂ : Finset ↥(box n) := Finset.univ.filter (fun v => v.val ∈ Q)
    refine ⟨K₁, K₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : v.val ∈ P₁ := (Finset.mem_filter.mp hv1).2
      have h2 : v.val ∈ x :: P₂ := hQpref.subset (Finset.mem_filter.mp hv2).2
      rw [hPeq, List.nodup_append] at hPnd
      exact hPnd.2.2 v.val h1 v.val h2 rfl
    · intro v hv1
      have h1 : v.val ∈ P := by rw [hPeq]; exact List.mem_append_left _ (Finset.mem_filter.mp hv1).2
      have := (hPm v.val h1).2
      rwa [extOf_mem _ v.property] at this
    · intro v hv2
      have h2 : v.val ∈ P := by rw [hPeq]; exact List.mem_append_right _ (hQpref.subset (Finset.mem_filter.mp hv2).2)
      have := (hPm v.val h2).2
      rwa [extOf_mem _ v.property] at this
    · intro ω' hagree
      refine ⟨a, haS, hEax, ⟨P₁, hP1h, hP1l, fun y hy => ?_, hP1c⟩⟩
      have hybox : y ∈ box n := hS_box (hP1S y hy)
      refine ⟨hP1S y hy, ?_⟩
      rw [extOf_mem _ hybox]
      exact hagree ⟨y, hybox⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    · intro ω' hagree
      refine ⟨w, hQ_in_box w (List.mem_of_getLast? hQl), hwk_eq, ⟨Q, hQh, hQl, fun y hy => ?_, hQc⟩⟩
      have hybox : y ∈ box n := hx_box x hxBdy (hQ_in_box y hy)
      refine ⟨hQ_in_box y hy, ?_⟩
      rw [extOf_mem _ hybox]
      exact hagree ⟨y, hybox⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  unfold thetaZ2 phi
  calc probZ2 (box n) (fun _ => p) (armBox n)
      ≤ prob (fun _ : ↥(box n) => p) (fun ω => ∃ x ∈ extBdy S,
          DisjOcc (fun ω' : ↥(box n) → Bool => touchIn S x (extOf (box n) ω'))
                  (fun ω' : ↥(box n) → Bool => armBoxAt x k (extOf (box n) ω')) ω) :=
        prob_mono (fun _ => hp) hinc
    _ ≤ ∑ x ∈ extBdy S, prob (fun _ : ↥(box n) => p)
          (DisjOcc (fun ω' : ↥(box n) → Bool => touchIn S x (extOf (box n) ω'))
                   (fun ω' : ↥(box n) → Bool => armBoxAt x k (extOf (box n) ω'))) :=
        prob_exists_finset_le (extBdy S) (fun _ => hp) _
    _ ≤ ∑ x ∈ extBdy S,
          probZ2 (box n) (fun _ => p) (touchIn S x) *
          probZ2 (box n) (fun _ => p) (armBoxAt x k) := by
        refine Finset.sum_le_sum fun x _ => prob_bk (fun _ => hp) ?_ ?_
        · intro ω₁ ω₂ hle h1
          exact touchIn_increasing S x _ _ (fun y hy => by
            by_cases hyn : y ∈ box n
            · rw [extOf_mem _ hyn] at hy ⊢; exact hle ⟨y, hyn⟩ hy
            · simp [extOf, hyn] at hy) h1
        · intro ω₁ ω₂ hle h1
          exact armBoxAt_increasing x k _ _ (fun y hy => by
            by_cases hyn : y ∈ box n
            · rw [extOf_mem _ hyn] at hy ⊢; exact hle ⟨y, hyn⟩ hy
            · simp [extOf, hyn] at hy) h1
    _ = ∑ x ∈ extBdy S, probZ2 S (fun _ => p) (touchIn S x) * thetaZ2 k p := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [probZ2_restrict hS_box _ (touchIn_dependsOn' S x),
            probZ2_restrict (hx_box x hx) _ (armBoxAt_dependsOn x k),
            probZ2_armBoxAt_eq_thetaZ2 x k p]
    _ = (∑ x ∈ extBdy S, probZ2 S (fun _ => p) (touchIn S x)) * thetaZ2 k p := by
        rw [Finset.sum_mul]
private lemma phi_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (S : Finset Z2) : 0 ≤ phi p S :=
  Finset.sum_nonneg fun _ _ => prob_nonneg (fun _ => hp) _
private lemma subcritical_exp_decay {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {S : Finset Z2}
    (h0S : ((0 : ℤ), (0 : ℤ)) ∈ S) (hphi : phi p S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, thetaZ2 n p ≤ C * Real.exp (-c * (n : ℝ)) := by
  let L : ℕ := S.sup (fun u => (lInf u).toNat)
  have hSL : S ⊆ box L := by
    intro u hu
    rw [mem_box]
    have h1 : (lInf u).toNat ≤ L := Finset.le_sup (f := fun u => (lInf u).toNat) hu
    have h2 : 0 ≤ lInf u := lInf_nonneg u
    omega
  have hpow : ∀ n : ℕ, thetaZ2 n p ≤ (phi p S) ^ (n / (L + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < L + 1
      · rw [Nat.div_eq_of_lt hn, pow_zero]
        exact prob_le_one (fun _ => hp) _
      · push Not at hn
        have hlt : n - (L + 1) < n := by omega
        have hdiv : n / (L + 1) = (n - (L + 1)) / (L + 1) + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hn]
          rw [Nat.add_div_right _ (Nat.succ_pos L)]
        rw [hdiv, pow_succ, mul_comm]
        exact le_trans (thetaZ2_step_le hp h0S hSL hn)
          (mul_le_mul_of_nonneg_left (ih _ hlt) (phi_nonneg hp S))
  have hphi_nn : 0 ≤ phi p S := phi_nonneg hp S
  by_cases hphi0 : phi p S = 0
  · refine ⟨Real.exp 1, Real.exp_pos 1, 1 / ((L + 1 : ℕ) : ℝ), by positivity, fun n => ?_⟩
    by_cases hn : n < L + 1
    · have h1 : thetaZ2 n p ≤ 1 := prob_le_one (fun _ => hp) _
      have hexp : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-(1 / ((L + 1 : ℕ) : ℝ)) * (n : ℝ)) := by
        rw [← Real.exp_add]
        have harg : (0 : ℝ) ≤ 1 + -(1 / ((L + 1 : ℕ) : ℝ)) * (n : ℝ) := by
          have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
          have hnle : (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt hn
          rw [neg_mul, one_div, inv_mul_eq_div]
          have : (n : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hLpos).mpr hnle
          linarith
        exact Real.one_le_exp harg
      linarith
    · push Not at hn
      have hq : 1 ≤ n / (L + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mpr (by omega)
      have h0 : thetaZ2 n p ≤ 0 := by
        have := hpow n
        rw [hphi0, zero_pow (by omega)] at this
        exact this
      exact le_trans h0 (by positivity)
  · have hphi_pos : 0 < phi p S := lt_of_le_of_ne hphi_nn (Ne.symm hphi0)
    let α : ℝ := -Real.log (phi p S)
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hphi_pos hphi)
    let c : ℝ := α / ((L + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := by positivity
    refine ⟨Real.exp α, Real.exp_pos α, c, hc_pos, fun n => ?_⟩
    have h1 := hpow n
    have h2 : (phi p S) ^ (n / (L + 1)) = Real.exp (-α * ((n / (L + 1) : ℕ) : ℝ)) := by
      rw [← Real.exp_log hphi_pos, ← Real.exp_nat_mul]
      congr 1; simp [α]; ring
    rw [h2] at h1
    refine le_trans h1 ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hdiv_ge : (n : ℝ) / ((L + 1 : ℕ) : ℝ) - 1 ≤ ((n / (L + 1) : ℕ) : ℝ) := by
      have hmod : n = (L + 1) * (n / (L + 1)) + n % (L + 1) := (Nat.div_add_mod n (L + 1)).symm
      have hrem : ((n % (L + 1) : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mod_lt n (Nat.succ_pos L)
      have hcast : (n : ℝ) = ((L + 1 : ℕ) : ℝ) * ((n / (L + 1) : ℕ) : ℝ) + ((n % (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hLpos]
      nlinarith
    have hmul : α * ((n : ℝ) / ((L + 1 : ℕ) : ℝ) - 1) ≤ α * ((n / (L + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge (le_of_lt hα_pos)
    have hrew : -c * (n : ℝ) = -(α * ((n : ℝ) / ((L + 1 : ℕ) : ℝ))) := by
      simp only [c]; ring
    linarith
private def openToBdy (n : ℕ) (ω : Z2 → Bool) : Finset Z2 :=
  (box n).filter (fun v => ∃ z ∈ bdyBox n, ConnIn adjZ2 (box n) ω true v z)
private def closedBdyOf (n : ℕ) (ω : Z2 → Bool) : Finset Z2 :=
  (box n).filter (fun v => ω v = false ∧
    (v ∈ bdyBox n ∨ ∃ u ∈ openToBdy n ω, adjZ2 v u))
private def exploredS (n : ℕ) (ω : Z2 → Bool) : Finset Z2 :=
  box n \ (openToBdy n ω ∪ closedBdyOf n ω)
private lemma mem_openToBdy {n : ℕ} {ω : Z2 → Bool} {v : Z2} :
    v ∈ openToBdy n ω ↔ v ∈ box n ∧ ∃ z ∈ bdyBox n, ConnIn adjZ2 (box n) ω true v z := by
  simp [openToBdy]
private lemma openToBdy_open {n : ℕ} {ω : Z2 → Bool} {v : Z2} (hv : v ∈ openToBdy n ω) :
    ω v = true := by
  rcases (mem_openToBdy.mp hv).2 with ⟨z, _, P, hPh, _, hPm, _⟩
  exact (hPm v (List.mem_of_head? hPh)).2
private lemma zero_mem_openToBdy_iff {n : ℕ} {ω : Z2 → Bool} :
    ((0 : ℤ), (0 : ℤ)) ∈ openToBdy n ω ↔ armBox n ω := by
  simp [openToBdy, zero_mem_box, armBox]
private lemma exploredS_disj_bdyBox {n : ℕ} {ω : Z2 → Bool} {v : Z2}
    (hv : v ∈ exploredS n ω) : v ∉ bdyBox n := by
  intro hvb
  simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at hv
  cases hω : ω v
  · exact hv.2 (Or.inr (Finset.mem_filter.mpr ⟨hv.1, hω, Or.inl hvb⟩))
  · exact hv.2 (Or.inl (Finset.mem_filter.mpr ⟨hv.1, v, hvb, connIn_refl hv.1 hω⟩))
private lemma exploredS_not_adj_openToBdy {n : ℕ} {ω : Z2 → Bool} {u v : Z2}
    (hv : v ∈ exploredS n ω) (hu : u ∈ openToBdy n ω) (hadj : adjZ2 v u) : False := by
  simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at hv
  cases hω : ω v
  · exact hv.2 (Or.inr (Finset.mem_filter.mpr ⟨hv.1, hω, Or.inr ⟨u, hu, hadj⟩⟩))
  · rcases (mem_openToBdy.mp hu).2 with ⟨z, hz, hconn⟩
    have hstep := connIn_step hv.1 (mem_openToBdy.mp hu).1 hω (openToBdy_open hu) hadj
    exact hv.2 (Or.inl (Finset.mem_filter.mpr ⟨hv.1, z, hz, connIn_trans hstep hconn⟩))
private lemma exploredS_extBdy_sub_closedBdyOf {n : ℕ} {ω : Z2 → Bool} {x : Z2}
    (hx : x ∈ extBdy (exploredS n ω)) : x ∈ closedBdyOf n ω := by
  rcases mem_extBdy.mp hx with ⟨hxS, u, huS, hadj⟩
  have hu_box : u ∈ box n := (Finset.mem_sdiff.mp huS).1
  have hu_not_bdy : u ∉ bdyBox n := exploredS_disj_bdyBox huS
  have hx_box : x ∈ box n := by
    have hu_lt : lInf u < (n : ℤ) := by
      have hle := mem_box.mp hu_box
      have hne : lInf u ≠ (n : ℤ) := fun heq => hu_not_bdy (mem_bdyBox.mpr heq)
      omega
    have hstep : lInf (x - (0, 0)) ≤ lInf (u - (0, 0)) + 1 := lInf_step_adjZ2 hadj
    have h0 : ∀ z : Z2, z - ((0 : ℤ), (0 : ℤ)) = z := fun z => by ext <;> simp
    rw [h0, h0] at hstep
    rw [mem_box]; omega
  have hmemU : x ∈ openToBdy n ω ∪ closedBdyOf n ω := by
    by_contra hnot
    exact hxS (Finset.mem_sdiff.mpr ⟨hx_box, hnot⟩)
  rcases Finset.mem_union.mp hmemU with hopen | hclosed
  · exact absurd (exploredS_not_adj_openToBdy huS hopen hadj) id
  · exact hclosed
private lemma exploredS_eq_dependsOn (n : ℕ) (S₀ : Finset Z2) :
    DependsOnZ2 (box n \ S₀) (fun ω => exploredS n ω = S₀) := by
  suffices hdir : ∀ ω₁ ω₂ : Z2 → Bool, (∀ x ∈ box n \ S₀, ω₁ x = ω₂ x) →
      exploredS n ω₁ = S₀ → exploredS n ω₂ = S₀ by
    intro ω₁ ω₂ h
    exact ⟨hdir ω₁ ω₂ h, hdir ω₂ ω₁ (fun x hx => (h x hx).symm)⟩
  intro ω₁ ω₂ hagree hS1
  have hCeq : openToBdy n ω₁ = openToBdy n ω₂ := by
    ext v
    simp only [mem_openToBdy]
    constructor
    · rintro ⟨hvbox, z, hz, P, hPh, hPl, hPm, hPc⟩
      refine ⟨hvbox, z, hz, P, hPh, hPl, fun y hy => ⟨(hPm y hy).1, ?_⟩, hPc⟩
      have hyC : y ∈ openToBdy n ω₁ := by
        rcases List.append_of_mem hy with ⟨L₁, L₂, hPeq⟩
        refine mem_openToBdy.mpr ⟨(hPm y hy).1, z, hz, y :: L₂, rfl, ?_, ?_, ?_⟩
        · rw [hPeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hPl; exact hPl
        · intro w hw; exact hPm w (by rw [hPeq]; exact List.mem_append_right _ hw)
        · rw [hPeq] at hPc; exact (List.isChain_append.mp hPc).2.1
      have hyU : y ∈ box n \ S₀ := by
        rw [← hS1]; simp only [exploredS, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨(hPm y hy).1, fun h => h.2 (Or.inl hyC)⟩
      rw [← hagree y hyU]; exact (hPm y hy).2
    · rintro ⟨hvbox, z, hz, P, hPh, hPl, hPm, hPc⟩
      have hP_no_S0 : ∀ y ∈ P, y ∉ S₀ := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨y0, hy0P, hy0S⟩
        have hz_not_S0 : z ∉ S₀ := by
          rw [← hS1]; exact fun h => exploredS_disj_bdyBox h hz
        have hz_box : z ∈ box n := (hPm z (List.mem_of_getLast? hPl)).1
        have hzU : z ∈ box n \ S₀ := Finset.mem_sdiff.mpr ⟨hz_box, hz_not_S0⟩
        have hy0U : y0 ∉ box n \ S₀ := fun h => (Finset.mem_sdiff.mp h).2 hy0S
        have hrev_h : P.reverse.head? = some z := by rwa [List.head?_reverse]
        have hrev_c : P.reverse.IsChain adjZ2 :=
          List.isChain_reverse.mpr (hPc.imp fun _ _ h => adjZ2_symm h)
        rcases List.append_of_mem (List.mem_reverse.mpr hy0P) with ⟨A, B, hrev_eq⟩
        have hAh : (A ++ [y0]).head? = some z := by
          cases A with
          | nil => simp [hrev_eq] at hrev_h; subst hrev_h; exact absurd hy0S hz_not_S0
          | cons a as =>
            have : (a :: as ++ y0 :: B).head? = some z := by rwa [← hrev_eq]
            simpa using this
        have hAl : (A ++ [y0]).getLast? = some y0 := by simp
        have hAc : (A ++ [y0]).IsChain adjZ2 := by
          have h1 : A ++ y0 :: B = (A ++ [y0]) ++ B := by simp
          rw [hrev_eq, h1] at hrev_c
          exact (List.isChain_append.mp hrev_c).1
        rcases path_first_exit hAh hAl hzU hy0U hAc with
          ⟨P₁, P₂, a, x, hAeq, hP1h, hP1l, hP1U, haU, hxU, hEax, hP1c, _⟩
        have hP1_in_P : ∀ w ∈ P₁, w ∈ P := fun w hw => by
          have h1 : w ∈ A ++ [y0] := by rw [hAeq]; exact List.mem_append_left _ hw
          have h2 : w ∈ P.reverse := by
            rw [hrev_eq]
            rcases List.mem_append.mp h1 with hwA | hwy
            · exact List.mem_append_left _ hwA
            · simp at hwy; subst hwy; exact List.mem_append_right _ List.mem_cons_self
          exact List.mem_reverse.mp h2
        have hx_in_P : x ∈ P := by
          have h1 : x ∈ A ++ [y0] := by rw [hAeq]; exact List.mem_append_right _ List.mem_cons_self
          have h2 : x ∈ P.reverse := by
            rw [hrev_eq]
            rcases List.mem_append.mp h1 with hxA | hxy
            · exact List.mem_append_left _ hxA
            · simp at hxy; subst hxy; exact List.mem_append_right _ List.mem_cons_self
          exact List.mem_reverse.mp h2
        have hx_box : x ∈ box n := (hPm x hx_in_P).1
        have hxS0 : x ∈ S₀ := by
          by_contra hxnot
          exact hxU (Finset.mem_sdiff.mpr ⟨hx_box, hxnot⟩)
        have ha_open1 : a ∈ openToBdy n ω₁ := by
          have hconn_za : ConnIn adjZ2 (box n) ω₁ true z a := by
            refine ⟨P₁, hP1h, hP1l, fun w hw => ?_, hP1c⟩
            have hwP := hP1_in_P w hw
            refine ⟨(hPm w hwP).1, ?_⟩
            rw [hagree w (hP1U w hw)]
            exact (hPm w hwP).2
          exact mem_openToBdy.mpr ⟨(Finset.mem_sdiff.mp haU).1, z, hz,
            connIn_symm (fun _ _ h => adjZ2_symm h) hconn_za⟩
        exact exploredS_not_adj_openToBdy (hS1.symm ▸ hxS0) ha_open1 (adjZ2_symm hEax)
      refine ⟨hvbox, z, hz, P, hPh, hPl, fun y hy => ⟨(hPm y hy).1, ?_⟩, hPc⟩
      have hyU : y ∈ box n \ S₀ := Finset.mem_sdiff.mpr ⟨(hPm y hy).1, hP_no_S0 y hy⟩
      rw [hagree y hyU]; exact (hPm y hy).2
  have hBeq : closedBdyOf n ω₁ = closedBdyOf n ω₂ := by
    ext v
    simp only [closedBdyOf, Finset.mem_filter]
    by_cases hvS : v ∈ S₀
    · have hvS1 : v ∈ exploredS n ω₁ := hS1.symm ▸ hvS
      have hnb : v ∉ bdyBox n := exploredS_disj_bdyBox hvS1
      have hna : ¬ ∃ u ∈ openToBdy n ω₁, adjZ2 v u := by
        rintro ⟨u, hu, hadj⟩; exact exploredS_not_adj_openToBdy hvS1 hu hadj
      rw [← hCeq]
      constructor <;> rintro ⟨_, _, h | h⟩
      · exact absurd h hnb
      · exact absurd h hna
      · exact absurd h hnb
      · exact absurd h hna
    · rw [← hCeq]
      constructor <;> rintro ⟨hvbox, hω, hcond⟩ <;>
        refine ⟨hvbox, ?_, hcond⟩
      · rwa [← hagree v (Finset.mem_sdiff.mpr ⟨hvbox, hvS⟩)]
      · rwa [hagree v (Finset.mem_sdiff.mpr ⟨hvbox, hvS⟩)]
  unfold exploredS
  rw [← hCeq, ← hBeq]
  exact hS1
private lemma closed_pivotal_of_zero_closedBdy {n : ℕ} (ω : ↥(box n) → Bool)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ closedBdyOf n (extOf (box n) ω)) :
    ω ⟨(0, 0), zero_mem_box n⟩ = false ∧
      Pivotal (fun ω' : ↥(box n) → Bool => armBox n (extOf (box n) ω'))
              ⟨(0, 0), zero_mem_box n⟩ ω := by
  simp only [closedBdyOf, Finset.mem_filter] at h0
  rcases h0 with ⟨_, hω0, hcond⟩
  have hω0' : ω ⟨(0, 0), zero_mem_box n⟩ = false := by
    rwa [extOf_mem _ (zero_mem_box n)] at hω0
  refine ⟨hω0', ?_, ?_⟩
  ·
    dsimp only
    set ω1 := @Function.update (↥(box n)) (fun _ => Bool) (Classical.decEq _) ω ⟨(0, 0), zero_mem_box n⟩ true
    have hω1_0 : extOf (box n) ω1 (0, 0) = true := by
      rw [extOf_mem _ (zero_mem_box n)]; simp [ω1]
    have hω1_ge : ∀ x, extOf (box n) ω x = true → extOf (box n) ω1 x = true := by
      intro x hx
      by_cases hxn : x ∈ box n
      · rw [extOf_mem _ hxn] at hx ⊢
        by_cases hx0 : x = (0, 0)
        · subst hx0; simp [ω1]
        · have hne : (⟨x, hxn⟩ : ↥(box n)) ≠ ⟨(0, 0), zero_mem_box n⟩ := fun h => hx0 (congrArg Subtype.val h)
          simp [ω1, hne, hx]
      · simp [extOf, hxn] at hx
    rcases hcond with h0bdy | ⟨u, hu, hadj⟩
    · exact ⟨(0, 0), h0bdy, connIn_refl (zero_mem_box n) hω1_0⟩
    · rcases (mem_openToBdy.mp hu).2 with ⟨z, hz, hconn⟩
      have hconn1 := connIn_increasing (box n) u z _ _ hω1_ge hconn
      have hu1 : extOf (box n) ω1 u = true := hω1_ge u (openToBdy_open hu)
      exact ⟨z, hz, connIn_trans (connIn_step (zero_mem_box n) (mem_openToBdy.mp hu).1 hω1_0 hu1 hadj) hconn1⟩
  ·
    intro ⟨z, _, P, hPh, _, hPm, _⟩
    have h := (hPm (0, 0) (List.mem_of_head? hPh)).2
    rw [extOf_mem _ (zero_mem_box n)] at h
    simp at h
private lemma closed_pivotal_of_exploredS_touch {n : ℕ} (ω : ↥(box n) → Bool)
    {x : Z2} (hx : x ∈ extBdy (exploredS n (extOf (box n) ω)))
    (htouch : touchIn (exploredS n (extOf (box n) ω)) x (extOf (box n) ω)) :
    ∃ hxbox : x ∈ box n,
      ω ⟨x, hxbox⟩ = false ∧
      Pivotal (fun ω' : ↥(box n) → Bool => armBox n (extOf (box n) ω')) ⟨x, hxbox⟩ ω := by
  have hxc : x ∈ closedBdyOf n (extOf (box n) ω) := exploredS_extBdy_sub_closedBdyOf hx
  simp only [closedBdyOf, Finset.mem_filter] at hxc
  rcases hxc with ⟨hxbox, hωx, hcond⟩
  have hωx' : ω ⟨x, hxbox⟩ = false := by rwa [extOf_mem _ hxbox] at hωx
  refine ⟨hxbox, hωx', ?_, ?_⟩
  ·
    dsimp only
    set ω1 := @Function.update (↥(box n)) (fun _ => Bool) (Classical.decEq _) ω ⟨x, hxbox⟩ true
    have hω1_x : extOf (box n) ω1 x = true := by
      rw [extOf_mem _ hxbox]; simp [ω1]
    have hω1_ge : ∀ y, extOf (box n) ω y = true → extOf (box n) ω1 y = true := by
      intro y hy
      by_cases hyn : y ∈ box n
      · rw [extOf_mem _ hyn] at hy ⊢
        by_cases hyx : y = x
        · subst hyx; simp [ω1]
        · have hne : (⟨y, hyn⟩ : ↥(box n)) ≠ ⟨x, hxbox⟩ := fun h => hyx (congrArg Subtype.val h)
          simp [ω1, hne, hy]
      · simp [extOf, hyn] at hy
    rcases htouch with ⟨u, huS, hadj_ux, hconn_0u⟩
    have hS_sub : exploredS n (extOf (box n) ω) ⊆ box n := Finset.sdiff_subset
    have hconn_0u1 : ConnIn adjZ2 (box n) (extOf (box n) ω1) true (0, 0) u :=
      connIn_increasing (box n) (0, 0) u _ _ hω1_ge (connIn_mono_V hS_sub hconn_0u)
    have hu1 : extOf (box n) ω1 u = true := by
      rcases hconn_0u1 with ⟨P, _, hPl, hPm, _⟩
      exact (hPm u (List.mem_of_getLast? hPl)).2
    have hconn_0x1 : ConnIn adjZ2 (box n) (extOf (box n) ω1) true (0, 0) x :=
      connIn_trans hconn_0u1 (connIn_step (hS_sub huS) hxbox hu1 hω1_x hadj_ux)
    rcases hcond with hxbdy | ⟨w, hw, hadj_xw⟩
    · exact ⟨x, hxbdy, hconn_0x1⟩
    · rcases (mem_openToBdy.mp hw).2 with ⟨z, hz, hconn_wz⟩
      have hconn_wz1 := connIn_increasing (box n) w z _ _ hω1_ge hconn_wz
      have hw1 : extOf (box n) ω1 w = true := hω1_ge w (openToBdy_open hw)
      exact ⟨z, hz, connIn_trans hconn_0x1
        (connIn_trans (connIn_step hxbox (mem_openToBdy.mp hw).1 hω1_x hw1 hadj_xw) hconn_wz1)⟩
  ·
    dsimp only
    have hupd : @Function.update (↥(box n)) (fun _ => Bool) (Classical.decEq _) ω ⟨x, hxbox⟩ false = ω := by
      funext v
      by_cases hv : v = ⟨x, hxbox⟩
      · subst hv; simp [hωx']
      · simp [hv]
    rw [hupd]
    intro harm
    have h0open : ((0 : ℤ), (0 : ℤ)) ∈ openToBdy n (extOf (box n) ω) :=
      zero_mem_openToBdy_iff.mpr harm
    rcases htouch with ⟨_, _, _, P, hPh, _, hPm, _⟩
    have h0S : ((0 : ℤ), (0 : ℤ)) ∈ exploredS n (extOf (box n) ω) :=
      (hPm (0, 0) (List.mem_of_head? hPh)).1
    simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at h0S
    exact h0S.2 (Or.inl h0open)
private lemma dct_diff_ineq {n : ℕ} {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hphi : ∀ S : Finset Z2, ((0 : ℤ), (0 : ℤ)) ∈ S → 1 ≤ phi p S) :
    1 - thetaZ2 n p ≤ (1 - p) * ∑ v : ↥(box n),
      prob (fun _ : ↥(box n) => p)
        (Pivotal (fun ω => armBox n (extOf (box n) ω)) v) := by
  let Arm : (↥(box n) → Bool) → Prop := fun ω => armBox n (extOf (box n) ω)
  let q : ↥(box n) → ℝ := fun _ => p
  have hRHS : (1 - p) * ∑ v : ↥(box n), prob q (Pivotal Arm v) =
      ∑ v : ↥(box n), prob q (fun ω => ω v = false ∧ Pivotal Arm v ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => (prob_closed_and_pivotal q Arm v).symm
  rw [hRHS]
  let candS : Finset (Finset Z2) := (box n).powerset.filter (fun S₀ => ((0 : ℤ), (0 : ℤ)) ∈ S₀)
  let E0 : (↥(box n) → Bool) → Prop := fun ω => ((0 : ℤ), (0 : ℤ)) ∈ closedBdyOf n (extOf (box n) ω)
  let ES : Finset Z2 → (↥(box n) → Bool) → Prop := fun S₀ ω => exploredS n (extOf (box n) ω) = S₀
  have hpart : ∀ ω : ↥(box n) → Bool, ¬ Arm ω ↔ E0 ω ∨ ∃ S₀ ∈ candS, ES S₀ ω := by
    intro ω
    constructor
    · intro hnot
      have h0notC : ((0 : ℤ), (0 : ℤ)) ∉ openToBdy n (extOf (box n) ω) :=
        fun h => hnot (zero_mem_openToBdy_iff.mp h)
      by_cases h0B : E0 ω
      · exact Or.inl h0B
      · right
        refine ⟨exploredS n (extOf (box n) ω), ?_, rfl⟩
        simp only [candS, Finset.mem_filter, Finset.mem_powerset, exploredS, Finset.mem_sdiff,
          Finset.mem_union]
        exact ⟨Finset.sdiff_subset, zero_mem_box n, fun h => h.elim h0notC h0B⟩
    · rintro (h0B | ⟨S₀, hS₀, hEq⟩)
      · intro harm
        have h0C := zero_mem_openToBdy_iff.mpr harm
        have h1 := openToBdy_open h0C
        have h2 := (Finset.mem_filter.mp h0B).2.1
        rw [h1] at h2; cases h2
      · intro harm
        have h0C := zero_mem_openToBdy_iff.mpr harm
        have h0S : ((0 : ℤ), (0 : ℤ)) ∈ exploredS n (extOf (box n) ω) := by
          rw [hEq]; exact (Finset.mem_filter.mp hS₀).2
        simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at h0S
        exact h0S.2 (Or.inl h0C)
  have h1_minus : 1 - thetaZ2 n p = prob q E0 + ∑ S₀ ∈ candS, prob q (ES S₀) := by
    have hcomp : 1 - thetaZ2 n p = prob q (fun ω => ¬ Arm ω) := by
      unfold thetaZ2 probZ2
      linarith [prob_add_compl q Arm]
    rw [hcomp, prob_congr hpart]
    rw [prob_union_disjoint]
    · congr 1
      refine prob_exists_finset_eq_sum candS q ES fun S₁ _ S₂ _ hne ω ⟨h1, h2⟩ => hne (h1.symm.trans h2)
    · intro ω ⟨h0B, S₀, hS₀, hEq⟩
      have h0S : ((0 : ℤ), (0 : ℤ)) ∈ exploredS n (extOf (box n) ω) := by
        rw [hEq]; exact (Finset.mem_filter.mp hS₀).2
      simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at h0S
      exact h0S.2 (Or.inr h0B)
  rw [h1_minus]
  have hsum_piv : ∀ S₀ ∈ candS,
      prob q (ES S₀) ≤ ∑ v : ↥(box n), prob q (fun ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω) := by
    intro S₀ hS₀
    have h0S₀ : ((0 : ℤ), (0 : ℤ)) ∈ S₀ := (Finset.mem_filter.mp hS₀).2
    have hS₀_box : S₀ ⊆ box n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀).1
    have h1 := hphi S₀ h0S₀
    have hprod_le : prob q (ES S₀) ≤ prob q (ES S₀) * phi p S₀ := by
      nlinarith [prob_nonneg (p := q) (fun _ => hp) (ES S₀)]
    refine le_trans hprod_le ?_
    unfold phi
    rw [Finset.mul_sum]
    let B₀ : Finset ↥(box n) := Finset.univ.filter (fun v : ↥(box n) => v.val ∈ extBdy S₀)
    have hstep1 : ∑ x ∈ extBdy S₀, prob q (ES S₀) * probZ2 S₀ (fun _ => p) (touchIn S₀ x) =
        ∑ x ∈ extBdy S₀, prob q (fun ω => ES S₀ ω ∧ touchIn S₀ x (extOf (box n) ω)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdep1 : DependsOn (Finset.univ.filter (fun v : ↥(box n) => v.val ∉ S₀)) (ES S₀) := by
        intro ω₁ ω₂ h
        refine exploredS_eq_dependsOn n S₀ _ _ fun y hy => ?_
        rcases Finset.mem_sdiff.mp hy with ⟨hybox, hyS⟩
        rw [extOf_mem _ hybox, extOf_mem _ hybox]
        exact h ⟨y, hybox⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩)
      have hdep2 : DependsOn (Finset.univ.filter (fun v : ↥(box n) => v.val ∈ S₀))
          (fun ω => touchIn S₀ x (extOf (box n) ω)) := by
        intro ω₁ ω₂ h
        refine touchIn_dependsOn' S₀ x _ _ fun y hy => ?_
        have hybox := hS₀_box hy
        rw [extOf_mem _ hybox, extOf_mem _ hybox]
        exact h ⟨y, hybox⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      have hdisj : Disjoint (Finset.univ.filter (fun v : ↥(box n) => v.val ∉ S₀))
                            (Finset.univ.filter (fun v : ↥(box n) => v.val ∈ S₀)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [prob_indep_of_support hdisj hdep1 hdep2]
      exact congrArg (prob q (ES S₀) * ·)
        (probZ2_restrict hS₀_box (fun _ => p) (touchIn_dependsOn' S₀ x)).symm
    rw [hstep1]
    have hstep2 : ∑ x ∈ extBdy S₀, prob q (fun ω => ES S₀ ω ∧ touchIn S₀ x (extOf (box n) ω)) =
        ∑ v ∈ B₀, prob q (fun ω => ES S₀ ω ∧ touchIn S₀ v.val (extOf (box n) ω)) := by
      symm
      refine Finset.sum_bij_ne_zero (fun v _ _ => v.val)
        (fun v hv _ => (Finset.mem_filter.mp hv).2)
        (fun v₁ _ _ v₂ _ _ h => Subtype.ext h)
        (fun x hx hnz => ?_)
        (fun _ _ _ => rfl)
      have hex : ∃ ω : ↥(box n) → Bool, ES S₀ ω ∧ touchIn S₀ x (extOf (box n) ω) := by
        by_contra hnot; push Not at hnot
        have hzero : prob q (fun ω => ES S₀ ω ∧ touchIn S₀ x (extOf (box n) ω)) = 0 := by
          unfold prob; exact Finset.sum_eq_zero fun ω _ => if_neg (fun h => hnot ω h.1 h.2)
        exact hnz hzero
      rcases hex with ⟨ω, hEq, _⟩
      have hx_eq : x ∈ extBdy (exploredS n (extOf (box n) ω)) := hEq.symm ▸ hx
      have hxbox : x ∈ box n := (Finset.mem_filter.mp (exploredS_extBdy_sub_closedBdyOf hx_eq)).1
      exact ⟨⟨x, hxbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hnz, rfl⟩
    rw [hstep2]
    calc ∑ v ∈ B₀, prob q (fun ω => ES S₀ ω ∧ touchIn S₀ v.val (extOf (box n) ω))
        ≤ ∑ v ∈ B₀, prob q (fun ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω) := by
          refine Finset.sum_le_sum fun v hv => prob_mono (fun _ => hp) fun ω ⟨hEq, htouch⟩ => ?_
          have hvx : v.val ∈ extBdy (exploredS n (extOf (box n) ω)) :=
            hEq.symm ▸ (Finset.mem_filter.mp hv).2
          have htouch' : touchIn (exploredS n (extOf (box n) ω)) v.val (extOf (box n) ω) :=
            hEq.symm ▸ htouch
          rcases closed_pivotal_of_exploredS_touch ω hvx htouch' with ⟨_, hf, hpiv⟩
          exact ⟨hEq, hf, hpiv⟩
      _ ≤ ∑ v : ↥(box n), prob q (fun ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun v => prob_nonneg (fun _ => hp) _
  have hE0_le : prob q E0 ≤ ∑ v : ↥(box n), prob q (fun ω => E0 ω ∧ ω v = false ∧ Pivotal Arm v ω) := by
    let v0 : ↥(box n) := ⟨(0, 0), zero_mem_box n⟩
    let gE : ↥(box n) → ℝ := fun v => prob q (fun ω => E0 ω ∧ ω v = false ∧ Pivotal Arm v ω)
    have hsingle : prob q E0 ≤ gE v0 :=
      prob_mono (fun _ => hp) fun ω h0 =>
        ⟨h0, closed_pivotal_of_zero_closedBdy ω h0⟩
    have hle_sum : gE v0 ≤ ∑ v : ↥(box n), gE v :=
      Finset.single_le_sum (f := gE) (fun v _ => prob_nonneg (p := q) (fun _ => hp) _) (Finset.mem_univ v0)
    exact le_trans hsingle hle_sum
  calc prob q E0 + ∑ S₀ ∈ candS, prob q (ES S₀)
      ≤ (∑ v : ↥(box n), prob q (fun ω => E0 ω ∧ ω v = false ∧ Pivotal Arm v ω)) +
        ∑ S₀ ∈ candS, ∑ v : ↥(box n), prob q (fun ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω) :=
        add_le_add hE0_le (Finset.sum_le_sum fun S₀ hS₀ => hsum_piv S₀ hS₀)
    _ = ∑ v : ↥(box n), (prob q (fun ω => E0 ω ∧ ω v = false ∧ Pivotal Arm v ω) +
          ∑ S₀ ∈ candS, prob q (fun ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω)) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    _ ≤ ∑ v : ↥(box n), prob q (fun ω => ω v = false ∧ Pivotal Arm v ω) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← prob_exists_finset_eq_sum candS q
          (fun S₀ ω => ES S₀ ω ∧ ω v = false ∧ Pivotal Arm v ω)
          (fun S₁ _ S₂ _ hne ω ⟨h1, h2⟩ => hne (h1.1.symm.trans h2.1))]
        rw [← prob_union_disjoint]
        · refine prob_mono (fun _ => hp) fun ω h => ?_
          rcases h with ⟨_, hf, hpiv⟩ | ⟨_, _, _, hf, hpiv⟩ <;> exact ⟨hf, hpiv⟩
        · intro ω ⟨⟨h0B, _, _⟩, S₀, hS₀, hEq, _, _⟩
          have h0S : ((0 : ℤ), (0 : ℤ)) ∈ exploredS n (extOf (box n) ω) := by
            rw [hEq]; exact (Finset.mem_filter.mp hS₀).2
          simp only [exploredS, Finset.mem_sdiff, Finset.mem_union] at h0S
          exact h0S.2 (Or.inr h0B)
private lemma hasDerivAt_thetaZ2 (n : ℕ) (t : ℝ) :
    HasDerivAt (thetaZ2 n)
      (∑ v : ↥(box n), prob (fun _ : ↥(box n) => t)
        (Pivotal (fun ω => armBox n (extOf (box n) ω)) v)) t := by
  have h := hasDerivAt_prob_subset (V := ↥(box n)) (fun _ => (0 : ℝ)) Finset.univ
    (fun ω => armBox n (extOf (box n) ω))
    (fun ω₁ ω₂ hle h1 => armBox_increasing n _ _ (fun y hy => by
      by_cases hyn : y ∈ box n
      · rw [extOf_mem _ hyn] at hy ⊢; exact hle ⟨y, hyn⟩ hy
      · simp [extOf, hyn] at hy) h1) t
  convert h using 1
  · ext r; simp [thetaZ2, probZ2]
  · refine Finset.sum_congr rfl fun v _ => by simp
private lemma supercritical_lower_bound {p₀ p : ℝ} (hp₀ : 0 ≤ p₀) (hp₀p : p₀ ≤ p) (hp1 : p < 1)
    (hphi : ∀ S : Finset Z2, ((0 : ℤ), (0 : ℤ)) ∈ S → 1 ≤ phi p₀ S) (n : ℕ) :
    (p - p₀) / (1 - p₀) ≤ thetaZ2 n p := by
  have hphi_ge : ∀ t, p₀ ≤ t → t ≤ 1 → ∀ S : Finset Z2, ((0 : ℤ), (0 : ℤ)) ∈ S → 1 ≤ phi t S := by
    intro t ht0 ht1 S h0S
    refine le_trans (hphi S h0S) (Finset.sum_le_sum fun x _ => ?_)
    refine prob_mono_p (fun _ => ⟨hp₀, by linarith⟩) (fun _ => ⟨by linarith, ht1⟩)
      (fun _ => ht0) ?_
    intro ω₁ ω₂ hle h1
    exact touchIn_increasing S x _ _ (fun y hy => by
      by_cases hyS : y ∈ S
      · rw [extOf_mem _ hyS] at hy ⊢; exact hle ⟨y, hyS⟩ hy
      · simp [extOf, hyS] at hy) h1
  let f : ℝ → ℝ := fun t => (1 - thetaZ2 n t) / (1 - t)
  have hf_deriv : ∀ t ∈ Set.Icc p₀ p,
      HasDerivAt f
        ((-(∑ v : ↥(box n), prob (fun _ : ↥(box n) => t)
            (Pivotal (fun ω => armBox n (extOf (box n) ω)) v)) * (1 - t) +
          (1 - thetaZ2 n t)) / (1 - t) ^ 2) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hnum : HasDerivAt (fun r => 1 - thetaZ2 n r)
        (-(∑ v : ↥(box n), prob (fun _ : ↥(box n) => t)
            (Pivotal (fun ω => armBox n (extOf (box n) ω)) v))) t :=
      (hasDerivAt_thetaZ2 n t).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun r => (1 : ℝ) - r) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hdiv := hnum.fun_div hden ht1
    refine hdiv.congr_deriv ?_
    ring
  have hf_anti : AntitoneOn f (Set.Icc p₀ p) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc p₀ p) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc p₀ p := interior_subset ht
      rw [(hf_deriv t ht_mem).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hd := dct_diff_ineq (n := n) (p := t) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
        (hphi_ge t ht_mem.1 (by linarith [ht_mem.2]))
      linarith
  have hf_le : f p ≤ f p₀ :=
    hf_anti (Set.left_mem_Icc.mpr hp₀p) (Set.right_mem_Icc.mpr hp₀p) hp₀p
  have hθ0_nn : 0 ≤ thetaZ2 n p₀ := prob_nonneg (fun _ => ⟨hp₀, by linarith⟩) _
  have h1p0_pos : 0 < 1 - p₀ := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hf0_le : f p₀ ≤ 1 / (1 - p₀) := by
    dsimp only [f]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1p0_pos)
  have hle : (1 - thetaZ2 n p) / (1 - p) ≤ 1 / (1 - p₀) := le_trans hf_le hf0_le
  rw [div_le_div_iff₀ h1p_pos h1p0_pos] at hle
  rw [div_le_iff₀ h1p0_pos]
  nlinarith
end
end DCTSharpness
namespace AizenmanGrimmett
open DCTSharpness hiding box
private noncomputable abbrev box := DCTSharpness.box
private def adjDiag (u v : Z2) : Prop :=
  (u.1 - v.1 = 1 ∧ u.2 - v.2 = -1) ∨ (u.1 - v.1 = -1 ∧ u.2 - v.2 = 1)
private lemma adjDiag_symm {u v : Z2} (h : adjDiag u v) : adjDiag v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩
private lemma adjDiag_add (u v w : Z2) : adjDiag (u + w) (v + w) ↔ adjDiag u v := by
  simp only [adjDiag, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
private def adjT (u v : Z2) : Prop := adjZ2 u v ∨ adjDiag u v
private lemma adjT_symm {u v : Z2} (h : adjT u v) : adjT v u :=
  h.elim (fun h => Or.inl (adjZ2_symm h)) (fun h => Or.inr (adjDiag_symm h))
private lemma adjT_add (u v w : Z2) : adjT (u + w) (v + w) ↔ adjT u v := by
  simp only [adjT, adjZ2_add, adjDiag_add]
private def tDist (u v : Z2) : ℤ :=
  max (max |u.1 - v.1| |u.2 - v.2|) |(u.1 - v.1) + (u.2 - v.2)|
private lemma tDist_nonneg (u v : Z2) : 0 ≤ tDist u v :=
  le_trans (abs_nonneg _) (le_max_right _ _)
private lemma tDist_self (u : Z2) : tDist u u = 0 := by simp [tDist]
private lemma tDist_symm (u v : Z2) : tDist u v = tDist v u := by
  unfold tDist
  have h1 : |u.1 - v.1| = |v.1 - u.1| := abs_sub_comm _ _
  have h2 : |u.2 - v.2| = |v.2 - u.2| := abs_sub_comm _ _
  have h3 : |(u.1 - v.1) + (u.2 - v.2)| = |(v.1 - u.1) + (v.2 - u.2)| := by
    rw [← abs_neg]; congr 1; ring
  rw [h1, h2, h3]
private lemma tDist_add_right (u v w : Z2) : tDist (u + w) (v + w) = tDist u v := by
  simp only [tDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
private lemma tDist_sub_zero (u v : Z2) : tDist (u - v) (0, 0) = tDist u v := by
  simp only [tDist, Prod.fst_sub, Prod.snd_sub, sub_zero]
private lemma tDist_triangle (u v w : Z2) : tDist u w ≤ tDist u v + tDist v w := by
  unfold tDist
  have h1 : |u.1 - w.1| ≤ |u.1 - v.1| + |v.1 - w.1| := by
    have : u.1 - w.1 = (u.1 - v.1) + (v.1 - w.1) := by ring
    rw [this]; exact abs_add_le _ _
  have h2 : |u.2 - w.2| ≤ |u.2 - v.2| + |v.2 - w.2| := by
    have : u.2 - w.2 = (u.2 - v.2) + (v.2 - w.2) := by ring
    rw [this]; exact abs_add_le _ _
  have h3 : |(u.1 - w.1) + (u.2 - w.2)| ≤
      |(u.1 - v.1) + (u.2 - v.2)| + |(v.1 - w.1) + (v.2 - w.2)| := by
    have : (u.1 - w.1) + (u.2 - w.2) = ((u.1 - v.1) + (u.2 - v.2)) + ((v.1 - w.1) + (v.2 - w.2)) := by ring
    rw [this]; exact abs_add_le _ _
  simp only [max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [le_max_left |u.1 - v.1| |u.2 - v.2|,
      le_max_left (max |u.1 - v.1| |u.2 - v.2|) |(u.1 - v.1) + (u.2 - v.2)|,
      le_max_left |v.1 - w.1| |v.2 - w.2|,
      le_max_left (max |v.1 - w.1| |v.2 - w.2|) |(v.1 - w.1) + (v.2 - w.2)|]
  · linarith [le_max_right |u.1 - v.1| |u.2 - v.2|,
      le_max_left (max |u.1 - v.1| |u.2 - v.2|) |(u.1 - v.1) + (u.2 - v.2)|,
      le_max_right |v.1 - w.1| |v.2 - w.2|,
      le_max_left (max |v.1 - w.1| |v.2 - w.2|) |(v.1 - w.1) + (v.2 - w.2)|]
  · linarith [le_max_right (max |u.1 - v.1| |u.2 - v.2|) |(u.1 - v.1) + (u.2 - v.2)|,
      le_max_right (max |v.1 - w.1| |v.2 - w.2|) |(v.1 - w.1) + (v.2 - w.2)|]
private lemma lInf_sub_le_tDist (u v : Z2) : lInf (u - v) ≤ tDist u v :=
  le_max_left _ _
private lemma lInf_le_tDist_zero (u : Z2) : lInf u ≤ tDist u (0, 0) := by
  have h := lInf_sub_le_tDist u (0, 0)
  have h0 : u - ((0 : ℤ), (0 : ℤ)) = u := by ext <;> simp
  rwa [h0] at h
private lemma tDist_eq_one_of_adjT {u v : Z2} (h : adjT u v) : tDist u v = 1 := by
  unfold tDist
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
private lemma tDist_step_adjT {u v w : Z2} (h : adjT u v) :
    tDist v w ≤ tDist u w + 1 ∧ tDist u w ≤ tDist v w + 1 := by
  have h1 : tDist u v = 1 := tDist_eq_one_of_adjT h
  have h2 : tDist v u = 1 := by rw [tDist_symm]; exact h1
  exact ⟨by linarith [tDist_triangle v u w], by linarith [tDist_triangle u v w]⟩
private def adjZ2B (u v : Z2) : Bool :=
  (u.1 == v.1 && (u.2 - v.2).natAbs == 1) || (u.2 == v.2 && (u.1 - v.1).natAbs == 1)
private def adjDiagB (u v : Z2) : Bool :=
  (u.1 - v.1 == 1 && u.2 - v.2 == -1) || (u.1 - v.1 == -1 && u.2 - v.2 == 1)
private def adjTB (u v : Z2) : Bool := adjZ2B u v || adjDiagB u v
private def tDistB (u : Z2) : ℕ :=
  max (max u.1.natAbs u.2.natAbs) (u.1 + u.2).natAbs
private lemma adjZ2B_eq_true {u v : Z2} : adjZ2B u v = true ↔ adjZ2 u v := by
  have habs : ∀ k : ℤ, k.natAbs = 1 ↔ |k| = 1 := fun k => by
    rw [← Int.natCast_inj, Int.natCast_natAbs]; rfl
  unfold adjZ2B adjZ2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, habs]
private lemma adjDiagB_eq_true {u v : Z2} : adjDiagB u v = true ↔ adjDiag u v := by
  unfold adjDiagB adjDiag
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
private lemma adjTB_eq_true {u v : Z2} : adjTB u v = true ↔ adjT u v := by
  simp only [adjTB, adjT, Bool.or_eq_true, adjZ2B_eq_true, adjDiagB_eq_true]
private lemma tDistB_cast (u : Z2) : (tDistB u : ℤ) = tDist u (0, 0) := by
  unfold tDistB tDist
  simp only [sub_zero, Nat.cast_max, Int.natCast_natAbs]
private def isTChainB : List Z2 → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => adjTB a b && isTChainB (b :: rest)
private lemma isTChainB_eq_true {L : List Z2} : isTChainB L = true → L.IsChain adjT := by
  induction L with
  | nil => intro _; exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => intro _; exact List.isChain_singleton a
    | cons b bs =>
      intro h
      simp only [isTChainB, Bool.and_eq_true] at h
      exact List.isChain_cons_cons.mpr ⟨adjTB_eq_true.mp h.1, ih h.2⟩
private def checkWitness (a b : Z2) (p : List Z2 × List Z2) : Bool :=
  let L := p.1
  let R := p.2
  (L.head? == some a) && (R.getLast? == some b) &&
  L.tail.all (fun x => decide (tDistB x ≤ 2)) &&
  R.dropLast.all (fun x => decide (tDistB x ≤ 2)) &&
  isTChainB L && isTChainB R &&
  (match L.getLast?, R.head? with
   | some u, some w => adjDiagB u w
   | _, _ => false) &&
  L.all (fun x => R.all (fun y => (x != y) && !adjZ2B x y))
private def ringH3List : List (ℤ × ℤ) :=
  [(-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, -1), (-2, 3), (-1, -2), (-1, 3), (0, -3), (0, 3), (1, -3), (1, 2), (2, -3), (2, 1), (3, -3), (3, -2), (3, -1), (3, 0)]
private def h3WitnessCore (a b : ℤ × ℤ) : List (ℤ × ℤ) × List (ℤ × ℤ) :=
  match a, b with
  | (-3, 0), (-3, 2) => ([(-3, 0), (-2, 0), (-1, 0), (-1, 1), (-2, 1)], [(-3, 2)])
  | (-3, 0), (-3, 3) => ([(-3, 0), (-2, 0), (-1, 0), (-1, 1), (-2, 2)], [(-3, 3)])
  | (-3, 0), (-2, -1) => ([(-3, 0)], [(-2, -1)])
  | (-3, 0), (-2, 3) => ([(-3, 0), (-2, 0), (-1, 0), (-1, 1), (-1, 2)], [(-2, 3)])
  | (-3, 0), (-1, -2) => ([(-3, 0), (-2, 0)], [(-1, -1), (-1, -2)])
  | (-3, 0), (-1, 3) => ([(-3, 0), (-2, 0), (-1, 0), (0, 0), (0, 1)], [(-1, 2), (-1, 3)])
  | (-3, 0), (0, -3) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -2), (0, -3)])
  | (-3, 0), (0, 3) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3)])
  | (-3, 0), (1, -3) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -2), (1, -3)])
  | (-3, 0), (1, 2) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -1), (0, 0), (0, 1), (0, 2), (1, 2)])
  | (-3, 0), (2, -3) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -2), (1, -2), (2, -3)])
  | (-3, 0), (2, 1) => ([(-3, 0), (-2, 0), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (2, 1)])
  | (-3, 0), (3, -3) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -2), (1, -2), (2, -2), (3, -3)])
  | (-3, 0), (3, -2) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -2), (1, -2), (2, -2), (3, -2)])
  | (-3, 0), (3, -1) => ([(-3, 0), (-2, 0)], [(-1, -1), (0, -1), (1, -1), (2, -1), (3, -1)])
  | (-3, 0), (3, 0) => ([(-3, 0), (-2, 0), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (3, 0)])
  | (-3, 1), (-3, 3) => ([(-3, 1)], [(-2, 0), (-1, 0), (-1, 1), (-2, 2), (-3, 3)])
  | (-3, 1), (-2, -1) => ([(-3, 1)], [(-2, 0), (-2, -1)])
  | (-3, 1), (-2, 3) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1), (-1, 2)], [(-2, 3)])
  | (-3, 1), (-1, -2) => ([(-3, 1)], [(-2, 0), (-1, -1), (-1, -2)])
  | (-3, 1), (-1, 3) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1), (0, 2)], [(-1, 3)])
  | (-3, 1), (0, -3) => ([(-3, 1)], [(-2, 0), (-1, -1), (0, -2), (0, -3)])
  | (-3, 1), (0, 3) => ([(-3, 1)], [(-2, 0), (-1, 0), (0, 0), (0, 1), (0, 2), (0, 3)])
  | (-3, 1), (1, -3) => ([(-3, 1)], [(-2, 0), (-1, -1), (0, -2), (1, -3)])
  | (-3, 1), (1, 2) => ([(-3, 1), (-2, 1), (-2, 2), (-1, 2)], [(0, 1), (1, 1), (1, 2)])
  | (-3, 1), (2, -3) => ([(-3, 1)], [(-2, 0), (-1, 0), (0, -1), (1, -2), (2, -3)])
  | (-3, 1), (2, 1) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1)], [(1, 0), (2, 0), (2, 1)])
  | (-3, 1), (3, -3) => ([(-3, 1)], [(-2, 0), (-1, 0), (0, 0), (1, -1), (2, -2), (3, -3)])
  | (-3, 1), (3, -2) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1)], [(1, 0), (2, -1), (3, -2)])
  | (-3, 1), (3, -1) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1)], [(1, 0), (2, -1), (3, -1)])
  | (-3, 1), (3, 0) => ([(-3, 1), (-2, 1), (-1, 1), (0, 1)], [(1, 0), (2, 0), (3, 0)])
  | (-3, 2), (-2, -1) => ([(-3, 2)], [(-2, 1), (-2, 0), (-2, -1)])
  | (-3, 2), (-2, 3) => ([(-3, 2)], [(-2, 1), (-1, 1), (-1, 2), (-2, 3)])
  | (-3, 2), (-1, -2) => ([(-3, 2)], [(-2, 1), (-2, 0), (-1, -1), (-1, -2)])
  | (-3, 2), (-1, 3) => ([(-3, 2)], [(-2, 1), (-1, 1), (-1, 2), (-1, 3)])
  | (-3, 2), (0, -3) => ([(-3, 2)], [(-2, 1), (-2, 0), (-1, -1), (0, -2), (0, -3)])
  | (-3, 2), (0, 3) => ([(-3, 2)], [(-2, 1), (-1, 1), (0, 1), (0, 2), (0, 3)])
  | (-3, 2), (1, -3) => ([(-3, 2), (-2, 1), (-1, 0), (0, -1), (0, -2)], [(1, -3)])
  | (-3, 2), (1, 2) => ([(-3, 2), (-2, 2), (-1, 2)], [(0, 1), (1, 1), (1, 2)])
  | (-3, 2), (2, -3) => ([(-3, 2), (-2, 1), (-1, 0), (0, -1), (1, -2)], [(2, -3)])
  | (-3, 2), (2, 1) => ([(-3, 2), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 1)])
  | (-3, 2), (3, -3) => ([(-3, 2), (-2, 2), (-1, 1), (0, 0), (1, -1)], [(2, -2), (3, -3)])
  | (-3, 2), (3, -2) => ([(-3, 2), (-2, 2), (-1, 2), (0, 1), (1, 0)], [(2, -1), (3, -2)])
  | (-3, 2), (3, -1) => ([(-3, 2), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, -1)])
  | (-3, 2), (3, 0) => ([(-3, 2), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, 0)])
  | (-3, 3), (-2, -1) => ([(-3, 3)], [(-2, 2), (-2, 1), (-2, 0), (-2, -1)])
  | (-3, 3), (-1, -2) => ([(-3, 3)], [(-2, 2), (-2, 1), (-2, 0), (-1, -1), (-1, -2)])
  | (-3, 3), (-1, 3) => ([(-3, 3)], [(-2, 2), (-1, 2), (-1, 3)])
  | (-3, 3), (0, -3) => ([(-3, 3)], [(-2, 2), (-2, 1), (-2, 0), (-1, -1), (0, -2), (0, -3)])
  | (-3, 3), (0, 3) => ([(-3, 3)], [(-2, 2), (-1, 2), (0, 2), (0, 3)])
  | (-3, 3), (1, -3) => ([(-3, 3)], [(-2, 2), (-2, 1), (-2, 0), (-1, -1), (0, -2), (1, -3)])
  | (-3, 3), (1, 2) => ([(-3, 3)], [(-2, 2), (-1, 2), (0, 2), (1, 2)])
  | (-3, 3), (2, -3) => ([(-3, 3)], [(-2, 2), (-2, 1), (-1, 0), (0, -1), (1, -2), (2, -3)])
  | (-3, 3), (2, 1) => ([(-3, 3), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 1)])
  | (-3, 3), (3, -3) => ([(-3, 3)], [(-2, 2), (-1, 1), (0, 0), (1, -1), (2, -2), (3, -3)])
  | (-3, 3), (3, -2) => ([(-3, 3)], [(-2, 2), (-1, 2), (0, 1), (1, 0), (2, -1), (3, -2)])
  | (-3, 3), (3, -1) => ([(-3, 3), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, -1)])
  | (-3, 3), (3, 0) => ([(-3, 3), (-2, 2), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, 0)])
  | (-2, -1), (-2, 3) => ([(-2, -1), (-1, -1), (-1, 0), (-1, 1), (-1, 2)], [(-2, 3)])
  | (-2, -1), (-1, -2) => ([(-2, -1)], [(-1, -2)])
  | (-2, -1), (-1, 3) => ([(-2, -1), (-1, -1), (0, -1), (0, 0), (0, 1)], [(-1, 2), (-1, 3)])
  | (-2, -1), (0, -3) => ([(-2, -1), (-1, -1)], [(0, -2), (0, -3)])
  | (-2, -1), (0, 3) => ([(-2, -1), (-1, -1), (0, -1), (1, -1), (1, 0)], [(0, 1), (0, 2), (0, 3)])
  | (-2, -1), (1, -3) => ([(-2, -1), (-1, -1)], [(0, -2), (1, -3)])
  | (-2, -1), (1, 2) => ([(-2, -1), (-2, 0), (-1, 0)], [(0, -1), (1, -1), (1, 0), (1, 1), (1, 2)])
  | (-2, -1), (2, -3) => ([(-2, -1), (-1, -1)], [(0, -2), (1, -2), (2, -3)])
  | (-2, -1), (2, 1) => ([(-2, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (2, 1)])
  | (-2, -1), (3, -3) => ([(-2, -1), (-1, -1), (0, -1), (1, -1), (2, -2)], [(3, -3)])
  | (-2, -1), (3, -2) => ([(-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1)], [(3, -2)])
  | (-2, -1), (3, -1) => ([(-2, -1), (-2, 0), (-1, 0)], [(0, -1), (1, -1), (2, -1), (3, -1)])
  | (-2, -1), (3, 0) => ([(-2, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (3, 0)])
  | (-2, 3), (-1, -2) => ([(-2, 3)], [(-1, 2), (-1, 1), (-1, 0), (-1, -1), (-1, -2)])
  | (-2, 3), (0, -3) => ([(-2, 3)], [(-1, 2), (0, 1), (0, 0), (0, -1), (0, -2), (0, -3)])
  | (-2, 3), (0, 3) => ([(-2, 3)], [(-1, 2), (0, 2), (0, 3)])
  | (-2, 3), (1, -3) => ([(-2, 3)], [(-1, 2), (0, 1), (1, 0), (1, -1), (1, -2), (1, -3)])
  | (-2, 3), (1, 2) => ([(-2, 3)], [(-1, 2), (0, 2), (1, 2)])
  | (-2, 3), (2, -3) => ([(-2, 3)], [(-1, 2), (0, 1), (1, 0), (2, -1), (2, -2), (2, -3)])
  | (-2, 3), (2, 1) => ([(-2, 3), (-1, 2), (0, 2)], [(1, 1), (2, 1)])
  | (-2, 3), (3, -3) => ([(-2, 3)], [(-1, 2), (0, 1), (1, 0), (2, -1), (2, -2), (3, -3)])
  | (-2, 3), (3, -2) => ([(-2, 3), (-1, 2), (0, 1), (1, 0), (2, -1)], [(3, -2)])
  | (-2, 3), (3, -1) => ([(-2, 3), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, -1)])
  | (-2, 3), (3, 0) => ([(-2, 3), (-1, 2), (0, 2)], [(1, 1), (2, 0), (3, 0)])
  | (-1, -2), (-1, 3) => ([(-1, -2), (0, -2), (0, -1), (0, 0), (0, 1)], [(-1, 2), (-1, 3)])
  | (-1, -2), (0, -3) => ([(-1, -2)], [(0, -3)])
  | (-1, -2), (0, 3) => ([(-1, -2), (0, -2), (1, -2), (1, -1), (1, 0)], [(0, 1), (0, 2), (0, 3)])
  | (-1, -2), (1, -3) => ([(-1, -2), (0, -2)], [(1, -3)])
  | (-1, -2), (1, 2) => ([(-1, -2), (0, -2), (1, -2), (2, -2), (2, -1)], [(1, 0), (1, 1), (1, 2)])
  | (-1, -2), (2, -3) => ([(-1, -2), (0, -2), (1, -2)], [(2, -3)])
  | (-1, -2), (2, 1) => ([(-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (2, 1)])
  | (-1, -2), (3, -3) => ([(-1, -2), (0, -2), (1, -2), (2, -2)], [(3, -3)])
  | (-1, -2), (3, -2) => ([(-1, -2), (0, -2), (1, -2), (1, -1), (2, -1)], [(3, -2)])
  | (-1, -2), (3, -1) => ([(-1, -2), (0, -2), (0, -1), (0, 0), (1, 0)], [(2, -1), (3, -1)])
  | (-1, -2), (3, 0) => ([(-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 1)], [(1, 0), (2, 0), (3, 0)])
  | (-1, 3), (0, -3) => ([(-1, 3)], [(0, 2), (0, 1), (0, 0), (0, -1), (0, -2), (0, -3)])
  | (-1, 3), (1, -3) => ([(-1, 3), (0, 2), (0, 1)], [(1, 0), (1, -1), (1, -2), (1, -3)])
  | (-1, 3), (1, 2) => ([(-1, 3)], [(0, 2), (1, 2)])
  | (-1, 3), (2, -3) => ([(-1, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (2, -2), (2, -3)])
  | (-1, 3), (2, 1) => ([(-1, 3), (0, 2)], [(1, 1), (2, 1)])
  | (-1, 3), (3, -3) => ([(-1, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (2, -2), (3, -3)])
  | (-1, 3), (3, -2) => ([(-1, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (3, -2)])
  | (-1, 3), (3, -1) => ([(-1, 3), (0, 2)], [(1, 1), (2, 0), (3, -1)])
  | (-1, 3), (3, 0) => ([(-1, 3), (0, 2)], [(1, 1), (2, 0), (3, 0)])
  | (0, -3), (0, 3) => ([(0, -3), (0, -2)], [(-1, -1), (-1, 0), (0, 0), (0, 1), (0, 2), (0, 3)])
  | (0, -3), (1, 2) => ([(0, -3), (0, -2), (1, -2), (2, -2), (2, -1)], [(1, 0), (1, 1), (1, 2)])
  | (0, -3), (2, -3) => ([(0, -3), (0, -2), (1, -2)], [(2, -3)])
  | (0, -3), (2, 1) => ([(0, -3), (0, -2), (1, -2), (2, -2), (2, -1)], [(1, 0), (1, 1), (2, 1)])
  | (0, -3), (3, -3) => ([(0, -3), (0, -2), (1, -2), (2, -2)], [(3, -3)])
  | (0, -3), (3, -2) => ([(0, -3), (0, -2), (1, -2), (1, -1), (2, -1)], [(3, -2)])
  | (0, -3), (3, -1) => ([(0, -3), (0, -2), (0, -1), (0, 0), (1, 0)], [(2, -1), (3, -1)])
  | (0, -3), (3, 0) => ([(0, -3), (0, -2)], [(-1, -1), (-1, 0), (0, 0), (1, 0), (2, 0), (3, 0)])
  | (0, 3), (1, -3) => ([(0, 3), (0, 2), (0, 1)], [(1, 0), (1, -1), (1, -2), (1, -3)])
  | (0, 3), (1, 2) => ([(0, 3)], [(1, 2)])
  | (0, 3), (2, -3) => ([(0, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (2, -2), (2, -3)])
  | (0, 3), (2, 1) => ([(0, 3), (0, 2)], [(1, 1), (2, 1)])
  | (0, 3), (3, -3) => ([(0, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (2, -2), (3, -3)])
  | (0, 3), (3, -2) => ([(0, 3), (0, 2), (0, 1)], [(1, 0), (2, -1), (3, -2)])
  | (0, 3), (3, -1) => ([(0, 3), (0, 2)], [(1, 1), (2, 0), (3, -1)])
  | (0, 3), (3, 0) => ([(0, 3), (0, 2)], [(1, 1), (2, 0), (3, 0)])
  | (1, -3), (1, 2) => ([(1, -3), (1, -2), (2, -2), (2, -1)], [(1, 0), (1, 1), (1, 2)])
  | (1, -3), (2, 1) => ([(1, -3), (1, -2), (2, -2), (2, -1)], [(1, 0), (1, 1), (2, 1)])
  | (1, -3), (3, -3) => ([(1, -3), (1, -2), (2, -2)], [(3, -3)])
  | (1, -3), (3, -2) => ([(1, -3), (1, -2), (1, -1), (2, -1)], [(3, -2)])
  | (1, -3), (3, -1) => ([(1, -3)], [(0, -2), (0, -1), (1, -1), (2, -1), (3, -1)])
  | (1, -3), (3, 0) => ([(1, -3)], [(0, -2), (0, -1), (0, 0), (1, 0), (2, 0), (3, 0)])
  | (1, 2), (2, -3) => ([(1, 2), (1, 1), (1, 0)], [(2, -1), (2, -2), (2, -3)])
  | (1, 2), (2, 1) => ([(1, 2)], [(2, 1)])
  | (1, 2), (3, -3) => ([(1, 2), (1, 1), (2, 0), (2, -1), (2, -2)], [(3, -3)])
  | (1, 2), (3, -2) => ([(1, 2), (1, 1), (2, 0), (2, -1)], [(3, -2)])
  | (1, 2), (3, -1) => ([(1, 2), (1, 1)], [(2, 0), (3, -1)])
  | (1, 2), (3, 0) => ([(1, 2), (1, 1)], [(2, 0), (3, 0)])
  | (2, -3), (2, 1) => ([(2, -3), (2, -2)], [(1, -1), (1, 0), (1, 1), (2, 1)])
  | (2, -3), (3, -2) => ([(2, -3), (1, -2), (1, -1), (2, -1)], [(3, -2)])
  | (2, -3), (3, -1) => ([(2, -3)], [(1, -2), (1, -1), (2, -1), (3, -1)])
  | (2, -3), (3, 0) => ([(2, -3), (2, -2)], [(1, -1), (1, 0), (2, 0), (3, 0)])
  | (2, 1), (3, -3) => ([(2, 1), (2, 0), (2, -1), (2, -2)], [(3, -3)])
  | (2, 1), (3, -2) => ([(2, 1), (2, 0), (2, -1)], [(3, -2)])
  | (2, 1), (3, -1) => ([(2, 1), (2, 0)], [(3, -1)])
  | (2, 1), (3, 0) => ([(2, 1)], [(3, 0)])
  | (3, -3), (3, -1) => ([(3, -3)], [(2, -2), (2, -1), (3, -1)])
  | (3, -3), (3, 0) => ([(3, -3)], [(2, -2), (2, -1), (2, 0), (3, 0)])
  | (3, -2), (3, 0) => ([(3, -2)], [(2, -1), (2, 0), (3, 0)])
  | _, _ => ([], [])
private def h3Witness (a b : ℤ × ℤ) : List (ℤ × ℤ) × List (ℤ × ℤ) :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) then h3WitnessCore a b
  else let p := h3WitnessCore b a; (p.2.reverse, p.1.reverse)
private def H3BallList : List Z2 :=
  [(-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -3), (2, -2), (2, -1), (2, 0), (2, 1), (3, -3), (3, -2), (3, -1), (3, 0)]
private def diagH3List : List Z2 :=
  [(-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1)]
private lemma h3Witness_all_ok :
    ringH3List.all (fun a => ringH3List.all (fun b =>
      if a == b || adjZ2B a b then true else checkWitness a b (h3Witness a b))) = true := by
  decide
private lemma H3BallList_length : H3BallList.length = 37 := by decide
private lemma diagH3List_length : diagH3List.length = 30 := by decide
private lemma mem_ringH3List {u : Z2} : tDist u (0, 0) = 3 ↔ u ∈ ringH3List := by
  constructor
  · intro h
    have hx : |u.1| ≤ 3 := by
      unfold tDist at h; simp only [sub_zero] at h
      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_of_eq h))
    have hy : |u.2| ≤ 3 := by
      unfold tDist at h; simp only [sub_zero] at h
      exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_of_eq h))
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rcases abs_le.mp hy with ⟨hy1, hy2⟩
    have hcases : (u.1 = -3 ∨ u.1 = -2 ∨ u.1 = -1 ∨ u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3) ∧
        (u.2 = -3 ∨ u.2 = -2 ∨ u.2 = -1 ∨ u.2 = 0 ∨ u.2 = 1 ∨ u.2 = 2 ∨ u.2 = 3) := by omega
    rcases u with ⟨x, y⟩
    dsimp only at h hcases
    rcases hcases with ⟨hxc, hyc⟩
    rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert h; decide) | decide
  · intro hu
    have hall : ringH3List.all (fun w => decide (tDistB w = 3)) = true := by decide
    have := List.all_eq_true.mp hall u hu
    have h3 : tDistB u = 3 := of_decide_eq_true this
    rw [← tDistB_cast, h3]; rfl
private lemma mem_H3BallList {u : Z2} : tDist u (0, 0) ≤ 3 ↔ u ∈ H3BallList := by
  constructor
  · intro h
    have hx : |u.1| ≤ 3 := by
      unfold tDist at h; simp only [sub_zero] at h
      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
    have hy : |u.2| ≤ 3 := by
      unfold tDist at h; simp only [sub_zero] at h
      exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rcases abs_le.mp hy with ⟨hy1, hy2⟩
    have hcases : (u.1 = -3 ∨ u.1 = -2 ∨ u.1 = -1 ∨ u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3) ∧
        (u.2 = -3 ∨ u.2 = -2 ∨ u.2 = -1 ∨ u.2 = 0 ∨ u.2 = 1 ∨ u.2 = 2 ∨ u.2 = 3) := by omega
    rcases u with ⟨x, y⟩
    dsimp only at h hcases
    rcases hcases with ⟨hxc, hyc⟩
    rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; revert h; decide) | decide
  · intro hu
    have hall : H3BallList.all (fun w => decide (tDistB w ≤ 3)) = true := by decide
    have hle : tDistB u ≤ 3 := of_decide_eq_true (List.all_eq_true.mp hall u hu)
    rw [← tDistB_cast]; exact_mod_cast hle
private lemma mem_diagH3List {u : Z2} :
    (tDist u (0, 0) ≤ 3 ∧ tDist (u + ((1 : ℤ), (-1 : ℤ))) (0, 0) ≤ 3) ↔ u ∈ diagH3List := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u ∈ H3BallList := mem_H3BallList.mp h1
    have hv : u + ((1 : ℤ), (-1 : ℤ)) ∈ H3BallList := mem_H3BallList.mp h2
    have hall : H3BallList.all (fun w =>
        if decide (w + ((1 : ℤ), (-1 : ℤ)) ∈ H3BallList) then decide (w ∈ diagH3List) else true) = true := by
      decide
    have := List.all_eq_true.mp hall u hu
    simp only [hv, decide_true, ↓reduceIte, decide_eq_true_eq] at this
    exact this
  · intro hu
    have hall : diagH3List.all (fun w =>
        decide (tDistB w ≤ 3) && decide (tDistB (w + ((1 : ℤ), (-1 : ℤ))) ≤ 3)) = true := by
      decide
    have hboth := List.all_eq_true.mp hall u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
    rw [← tDistB_cast, ← tDistB_cast]
    exact ⟨by exact_mod_cast hboth.1, by exact_mod_cast hboth.2⟩
private lemma h3Witness_spec {a b : Z2}
    (ha : tDist a (0, 0) = 3) (hb : tDist b (0, 0) = 3)
    (hne : a ≠ b) (hnz : ¬ adjZ2 a b) :
    let L := (h3Witness a b).1
    let R := (h3Witness a b).2
    L.head? = some a ∧ R.getLast? = some b ∧
    (∀ x ∈ L.tail, tDist x (0, 0) ≤ 2) ∧
    (∀ x ∈ R.dropLast, tDist x (0, 0) ≤ 2) ∧
    L.IsChain adjT ∧ R.IsChain adjT ∧
    (∃ u w, L.getLast? = some u ∧ R.head? = some w ∧ adjDiag u w) ∧
    (∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ ¬ adjZ2 x y) := by
  have ha' : a ∈ ringH3List := mem_ringH3List.mp ha
  have hb' : b ∈ ringH3List := mem_ringH3List.mp hb
  have h1 := List.all_eq_true.mp h3Witness_all_ok a ha'
  have h2 := List.all_eq_true.mp h1 b hb'
  have hcond : (a == b || adjZ2B a b) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.eq_false_iff]
    exact ⟨hne, fun h => hnz (adjZ2B_eq_true.mp h)⟩
  rw [hcond] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, checkWitness, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at h2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨hLh, hRl⟩, hLt⟩, hRd⟩, hLc⟩, hRc⟩, hdiag⟩, hsep⟩
  refine ⟨hLh, hRl, ?_, ?_, isTChainB_eq_true hLc, isTChainB_eq_true hRc, ?_, ?_⟩
  · intro x hx; rw [← tDistB_cast]; exact_mod_cast hLt x hx
  · intro x hx; rw [← tDistB_cast]; exact_mod_cast hRd x hx
  · cases hLl : (h3Witness a b).1.getLast? with
    | none => simp [hLl] at hdiag
    | some u =>
      cases hRh : (h3Witness a b).2.head? with
      | none => simp [hLl, hRh] at hdiag
      | some w =>
        simp only [hLl, hRh] at hdiag
        exact ⟨u, w, rfl, rfl, adjDiagB_eq_true.mp hdiag⟩
  · intro x hx y hy
    have hxy := hsep x hx y hy
    exact ⟨hxy.1, fun hz => by rw [adjZ2B_eq_true.mpr hz] at hxy; cases hxy.2⟩
private def diagKey (u v : Z2) : Z2 :=
  if v = u + ((1 : ℤ), (-1 : ℤ)) then u else v
private lemma diagKey_symm {u v : Z2} (h : adjDiag u v) : diagKey u v = diagKey v u := by
  unfold diagKey
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hvu : u = v + ((1 : ℤ), (-1 : ℤ)) := by ext <;> simp <;> omega
    have huv : v ≠ u + ((1 : ℤ), (-1 : ℤ)) := by intro hc; have := congrArg Prod.fst hc; simp at this; omega
    rw [if_neg huv, if_pos hvu]
  · have huv : v = u + ((1 : ℤ), (-1 : ℤ)) := by ext <;> simp <;> omega
    have hvu : u ≠ v + ((1 : ℤ), (-1 : ℤ)) := by intro hc; have := congrArg Prod.fst hc; simp at this; omega
    rw [if_pos huv, if_neg hvu]
private lemma diagKey_spec {u v : Z2} (h : adjDiag u v) :
    (u = diagKey u v ∧ v = diagKey u v + ((1 : ℤ), (-1 : ℤ))) ∨
    (v = diagKey u v ∧ u = diagKey u v + ((1 : ℤ), (-1 : ℤ))) := by
  unfold diagKey
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have huv : v ≠ u + ((1 : ℤ), (-1 : ℤ)) := by intro hc; have := congrArg Prod.fst hc; simp at this; omega
    rw [if_neg huv]
    right; exact ⟨rfl, by ext <;> simp <;> omega⟩
  · have huv : v = u + ((1 : ℤ), (-1 : ℤ)) := by ext <;> simp <;> omega
    rw [if_pos huv]
    left; exact ⟨rfl, huv⟩
private lemma diagKey_eq_iff {u v p q : Z2} (h1 : adjDiag u v) (h2 : adjDiag p q)
    (heq : diagKey u v = diagKey p q) :
    (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  rcases diagKey_spec h1 with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
  rcases diagKey_spec h2 with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · left; exact ⟨hu.trans (heq.trans hp.symm), hv.trans (by rw [heq, ← hq])⟩
  · right; exact ⟨hu.trans (heq.trans hq.symm), hv.trans (by rw [heq, ← hp])⟩
  · right; exact ⟨hu.trans (by rw [heq, ← hq]), hv.trans (heq.trans hp.symm)⟩
  · left; exact ⟨hu.trans (by rw [heq, ← hp]), hv.trans (heq.trans hq.symm)⟩
private def diagKeysOfList : List Z2 → List Z2
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if adjDiagB a b then diagKey a b :: diagKeysOfList (b :: rest)
    else diagKeysOfList (b :: rest)
private lemma mem_diagKeysOfList {L : List Z2} {d : Z2} (hd : d ∈ diagKeysOfList L) :
    ∃ a b, a ∈ L ∧ b ∈ L ∧ adjDiag a b ∧ d = diagKey a b := by
  induction L with
  | nil => simp [diagKeysOfList] at hd
  | cons a rest ih =>
    cases rest with
    | nil => simp [diagKeysOfList] at hd
    | cons b bs =>
      unfold diagKeysOfList at hd
      split_ifs at hd with hab
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
            adjDiagB_eq_true.mp hab, rfl⟩
        · rcases ih hd' with ⟨x, y, hx, hy, hxy, rfl⟩
          exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, rfl⟩
      · rcases ih hd with ⟨x, y, hx, hy, hxy, rfl⟩
        exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, rfl⟩
private lemma chain_uses_diagKeys {L : List Z2} (hL : L.IsChain adjT) :
    L.IsChain (fun x y => adjZ2 x y ∨ (adjDiag x y ∧ diagKey x y ∈ diagKeysOfList L)) := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      rcases List.isChain_cons_cons.mp hL with ⟨hab, hrest⟩
      have ih' := ih hrest
      refine List.isChain_cons_cons.mpr ⟨?_, ih'.imp fun x y hxy => ?_⟩
      · rcases hab with hz | hd
        · exact Or.inl hz
        · right
          refine ⟨hd, ?_⟩
          unfold diagKeysOfList
          simp [adjDiagB_eq_true.mpr hd]
      · rcases hxy with hz | ⟨hd, hmem⟩
        · exact Or.inl hz
        · right
          refine ⟨hd, ?_⟩
          unfold diagKeysOfList
          split_ifs
          · exact List.mem_cons_of_mem _ hmem
          · exact hmem
noncomputable section
private def diagSites (n : ℕ) : Finset Z2 :=
  (box n).filter (fun u => u + ((1 : ℤ), (-1 : ℤ)) ∈ box n)
private abbrev HybridV (n : ℕ) := ↥(box n) ⊕ ↥(diagSites n)
private def interiorI (n : ℕ) : Finset Z2 :=
  (box n).filter (fun v => 4 ≤ tDist v (0, 0) ∧ lInf v + 4 ≤ (n : ℤ))
private def siteOf (n : ℕ) (ω : HybridV n → Bool) : Z2 → Bool :=
  fun u => if h : u ∈ box n then ω (Sum.inl ⟨u, h⟩) else false
private lemma siteOf_mem {n : ℕ} (ω : HybridV n → Bool) {u : Z2} (hu : u ∈ box n) :
    siteOf n ω u = ω (Sum.inl ⟨u, hu⟩) := dif_pos hu
private def adjHybrid (n : ℕ) (ω : HybridV n → Bool) (u v : Z2) : Prop :=
  adjZ2 u v ∨ (adjDiag u v ∧ ∃ h : diagKey u v ∈ diagSites n, ω (Sum.inr ⟨diagKey u v, h⟩) = true)
private lemma adjHybrid_symm {n : ℕ} (ω : HybridV n → Bool) {u v : Z2}
    (h : adjHybrid n ω u v) : adjHybrid n ω v u := by
  rcases h with hz | ⟨hd, hk, hω⟩
  · exact Or.inl (adjZ2_symm hz)
  · right
    refine ⟨adjDiag_symm hd, ?_⟩
    rw [diagKey_symm (adjDiag_symm hd)]
    exact ⟨hk, hω⟩
private lemma adjHybrid_le_adjT {n : ℕ} (ω : HybridV n → Bool) {u v : Z2}
    (h : adjHybrid n ω u v) : adjT u v :=
  h.elim Or.inl (fun h => Or.inr h.1)
private lemma adjHybrid_mono {n : ℕ} {ω₁ ω₂ : HybridV n → Bool}
    (hle : ∀ c, ω₁ c = true → ω₂ c = true) {u v : Z2}
    (h : adjHybrid n ω₁ u v) : adjHybrid n ω₂ u v := by
  rcases h with hz | ⟨hd, hk, hω⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hd, hk, hle _ hω⟩
private def armHybrid (n : ℕ) (ω : HybridV n → Bool) : Prop :=
  ∃ z ∈ bdyBox n, ConnIn (adjHybrid n ω) (box n) (siteOf n ω) true (0, 0) z
private lemma armHybrid_increasing (n : ℕ) : Increasing (armHybrid n) := by
  intro ω₁ ω₂ hle ⟨z, hz, P, hPh, hPl, hPm, hPc⟩
  refine ⟨z, hz, P, hPh, hPl, fun x hx => ⟨(hPm x hx).1, ?_⟩, hPc.imp fun a b hab => adjHybrid_mono hle hab⟩
  have hxbox := (hPm x hx).1
  rw [siteOf_mem _ hxbox]
  have h1 := (hPm x hx).2
  rw [siteOf_mem _ hxbox] at h1
  exact hle _ h1
private def pTS (n : ℕ) (t s : ℝ) : HybridV n → ℝ
  | Sum.inl v => if v.val ∈ interiorI n then t else (3 / 4 : ℝ)
  | Sum.inr _ => s
private def gTS (n : ℕ) (t s : ℝ) : ℝ :=
  prob (pTS n t s) (armHybrid n)
private def cAG : ℝ := (1 : ℝ) / ((37 : ℝ) * (6 : ℝ) ^ 67)
private lemma cAG_pos : 0 < cAG := by unfold cAG; positivity
private lemma cAG_le_half : cAG ≤ 1 / 2 := by
  unfold cAG
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ 67 := one_le_pow₀ (by norm_num)
  linarith
private lemma h3_in_box {n : ℕ} {v u : Z2} (hv : v ∈ interiorI n) (hu : tDist u v ≤ 3) :
    u ∈ box n ∧ u ≠ (0, 0) ∧ u ∉ bdyBox n := by
  simp only [interiorI, Finset.mem_filter, mem_box] at hv
  rcases hv with ⟨_, hv0, hvn⟩
  have hu_box : lInf u ≤ (n : ℤ) - 1 := by
    have htri : lInf u ≤ lInf v + lInf (u - v) := by
      have : u = v + (u - v) := by ext <;> simp
      conv_lhs => rw [this]
      exact lInf_add_le v (u - v)
    have hle := lInf_sub_le_tDist u v
    omega
  refine ⟨mem_box.mpr (by omega), ?_, ?_⟩
  · intro heq; subst heq
    have htri := tDist_triangle v (0, 0) (0, 0)
    rw [tDist_symm] at hu
    omega
  · intro hbdy
    have := mem_bdyBox.mp hbdy
    omega
private def siteBall (n : ℕ) (v : Z2) : Finset ↥(box n) :=
  Finset.univ.filter (fun u : ↥(box n) => tDist u.val v ≤ 3)
private def diagBall (n : ℕ) (v : Z2) : Finset ↥(diagSites n) :=
  Finset.univ.filter (fun d : ↥(diagSites n) =>
    tDist d.val v ≤ 3 ∧ tDist (d.val + ((1 : ℤ), (-1 : ℤ))) v ≤ 3)
private def modSet (n : ℕ) (v : Z2) : Finset (HybridV n) :=
  (siteBall n v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
  (diagBall n v).map ⟨Sum.inr, Sum.inr_injective⟩
private lemma card_siteBall_le (n : ℕ) (v : Z2) : (siteBall n v).card ≤ 37 := by
  have hsub : (siteBall n v).image (fun u : ↥(box n) => u.val - v) ⊆ H3BallList.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [List.mem_toFinset, ← mem_H3BallList, tDist_sub_zero]
    exact (Finset.mem_filter.mp hu).2
  have hinj : Set.InjOn (fun u : ↥(box n) => u.val - v) (siteBall n v : Set ↥(box n)) := by
    intro u₁ _ u₂ _ h
    exact Subtype.ext (sub_left_inj.mp h)
  calc (siteBall n v).card
      = ((siteBall n v).image (fun u : ↥(box n) => u.val - v)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H3BallList.toFinset.card := Finset.card_le_card hsub
    _ ≤ H3BallList.length := List.toFinset_card_le H3BallList
    _ = 37 := H3BallList_length
private lemma card_diagBall_le (n : ℕ) (v : Z2) : (diagBall n v).card ≤ 30 := by
  have hsub : (diagBall n v).image (fun d : ↥(diagSites n) => d.val - v) ⊆ diagH3List.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
    rw [List.mem_toFinset, ← mem_diagH3List]
    have hcond := (Finset.mem_filter.mp hd).2
    refine ⟨by rw [tDist_sub_zero]; exact hcond.1, ?_⟩
    have heq : d.val - v + ((1 : ℤ), (-1 : ℤ)) = (d.val + ((1 : ℤ), (-1 : ℤ))) - v := by ext <;> simp <;> ring
    rw [heq, tDist_sub_zero]
    exact hcond.2
  have hinj : Set.InjOn (fun d : ↥(diagSites n) => d.val - v) (diagBall n v : Set ↥(diagSites n)) := by
    intro d₁ _ d₂ _ h
    exact Subtype.ext (sub_left_inj.mp h)
  calc (diagBall n v).card
      = ((diagBall n v).image (fun d : ↥(diagSites n) => d.val - v)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ diagH3List.toFinset.card := Finset.card_le_card hsub
    _ ≤ diagH3List.length := List.toFinset_card_le diagH3List
    _ = 30 := diagH3List_length
private lemma card_modSet_le (n : ℕ) (v : Z2) : (modSet n v).card ≤ 67 := by
  unfold modSet
  calc ((siteBall n v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (diagBall n v).map ⟨Sum.inr, Sum.inr_injective⟩).card
      ≤ ((siteBall n v).map ⟨Sum.inl, Sum.inl_injective⟩).card +
        ((diagBall n v).map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_le _ _
    _ = (siteBall n v).card + (diagBall n v).card := by simp
    _ ≤ 37 + 30 := add_le_add (card_siteBall_le n v) (card_diagBall_le n v)
    _ = 67 := by norm_num
private lemma isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} {L : List α}
    (hL : L.IsChain R) (himp : ∀ a b, a ∈ L → b ∈ L → R a b → S a b) : L.IsChain S := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      rcases List.isChain_cons_cons.mp hL with ⟨hab, hrest⟩
      refine List.isChain_cons_cons.mpr ⟨himp a b List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hab,
        ih hrest fun x y hx hy hxy => himp x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) hxy⟩
private lemma list_prev_before_last {E : Z2 → Z2 → Prop} {Q : List Z2} {w : Z2}
    (hQl : Q.getLast? = some w) (hQc : Q.IsChain E) (hne : ∃ a ∈ Q, a ≠ w) :
    ∃ prev ∈ Q, prev ≠ w ∧ E prev w := by
  induction Q with
  | nil => simp at hQl
  | cons q0 qs ih =>
    cases qs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hQl
      rcases hne with ⟨a, ha, haw⟩
      simp only [List.mem_singleton] at ha
      exact absurd (ha.trans hQl) haw
    | cons q1 qs' =>
      have hql' : (q1 :: qs').getLast? = some w := by simpa using hQl
      rcases List.isChain_cons_cons.mp hQc with ⟨h01, hc'⟩
      by_cases hq1 : q1 = w
      · by_cases hq0 : q0 = w
        · rcases hne with ⟨a, ha, haw⟩
          have ha' : a ∈ q1 :: qs' := by
            rcases List.mem_cons.mp ha with rfl | hm
            · exact absurd hq0 haw
            · exact hm
          rcases ih hql' hc' ⟨a, ha', haw⟩ with ⟨prev, hpm, hpne, hpe⟩
          exact ⟨prev, List.mem_cons_of_mem _ hpm, hpne, hpe⟩
        · exact ⟨q0, List.mem_cons_self, hq0, hq1 ▸ h01⟩
      · rcases ih hql' hc' ⟨q1, List.mem_cons_self, hq1⟩ with ⟨prev, hpm, hpne, hpe⟩
        exact ⟨prev, List.mem_cons_of_mem _ hpm, hpne, hpe⟩
private lemma ag_local_pivot {n : ℕ} {v : Z2} (hv : v ∈ interiorI n)
    (hvbox : v ∈ box n) (ω : HybridV n → Bool)
    (hpiv : Pivotal (armHybrid n) (Sum.inl ⟨v, hvbox⟩) ω) :
    ∃ (ω' : HybridV n → Bool) (e : ↥(diagSites n)),
      e ∈ diagBall n v ∧
      (∀ c : HybridV n, c ∉ modSet n v → ω' c = ω c) ∧
      Pivotal (armHybrid n) (Sum.inr e) ω' := by
  rcases hpiv with ⟨hArm1, hNoArm0⟩
  set ω1 := @Function.update (HybridV n) (fun _ => Bool) (Classical.decEq _) ω (Sum.inl ⟨v, hvbox⟩) true
  set ω0 := @Function.update (HybridV n) (fun _ => Bool) (Classical.decEq _) ω (Sum.inl ⟨v, hvbox⟩) false
  rcases hArm1 with ⟨z, hz, Q, hQh, hQl, hQm, hQc⟩
  have hH3_disj0 : tDist (0, 0) v ≥ 4 := by
    rw [tDist_symm]; exact (Finset.mem_filter.mp hv).2.1
  have hH3_disjz : tDist z v ≥ 4 := by
    by_contra hlt; push Not at hlt
    exact (h3_in_box hv (by omega)).2.2 hz
  have hv_in_Q : v ∈ Q := by
    by_contra hvnot
    apply hNoArm0
    refine ⟨z, hz, Q, hQh, hQl, fun x hx => ⟨(hQm x hx).1, ?_⟩, ?_⟩
    · have hxv : x ≠ v := fun heq => hvnot (heq ▸ hx)
      have hxbox := (hQm x hx).1
      rw [siteOf_mem _ hxbox]
      have h1 := (hQm x hx).2
      rw [siteOf_mem _ hxbox] at h1
      have hne : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h =>
        hxv (congrArg Subtype.val (Sum.inl.inj h))
      simpa [ω0, ω1, hne] using h1
    · exact hQc.imp fun x y hxy => by
        rcases hxy with hz' | ⟨hd, hk, hω1⟩
        · exact Or.inl hz'
        · exact Or.inr ⟨hd, hk, by simpa [ω0, ω1] using hω1⟩
  rcases List.append_of_mem hv_in_Q with ⟨Q_pre, Q_suf, hQsplit⟩
  have hQ_pre_h : (Q_pre ++ [v]).head? = some (0, 0) := by
    cases Q_pre with
    | nil =>
      have hv0 : v = (0, 0) := by rw [hQsplit] at hQh; simpa using hQh
      rw [hv0, tDist_self] at hH3_disj0; omega
    | cons q0 qs =>
      have : (q0 :: qs ++ v :: Q_suf).head? = some (0, 0) := by rwa [← hQsplit]
      simpa using this
  have hQ_pre_l : (Q_pre ++ [v]).getLast? = some v := by simp
  have hQ_pre_c : (Q_pre ++ [v]).IsChain (adjHybrid n ω1) := by
    have h1 : Q_pre ++ v :: Q_suf = (Q_pre ++ [v]) ++ Q_suf := by simp
    rw [hQsplit, h1] at hQc
    exact (List.isChain_append.mp hQc).1
  rcases path_first_hit (T := fun u => tDist u v ≤ 3) hQ_pre_h hQ_pre_l (by simp [tDist_self]) hQ_pre_c with
    ⟨P0, a, hP0pref, hP0h, hP0l, ha_le3, hP0not, hP0c⟩
  have hP0_in_Q : ∀ x ∈ P0, x ∈ Q := fun x hx => by
    have h1 := hP0pref.subset hx
    rw [hQsplit]
    rcases List.mem_append.mp h1 with h | h
    · exact List.mem_append_left _ h
    · simp at h; subst h; exact List.mem_append_right _ List.mem_cons_self
  have ha_dist3 : tDist a v = 3 := by
    have ha0 : ((0 : ℤ), (0 : ℤ)) ≠ a := fun heq => by rw [← heq] at ha_le3; omega
    rcases list_prev_before_last hP0l hP0c ⟨(0, 0), List.mem_of_head? hP0h, ha0⟩ with
      ⟨prev, hpm, hpne, hpadj⟩
    have hgt : ¬ tDist prev v ≤ 3 := hP0not prev hpm hpne
    have hstep := (tDist_step_adjT (w := v) (adjHybrid_le_adjT _ hpadj)).2
    omega
  have hQrev_h : Q.reverse.head? = some z := by rwa [List.head?_reverse]
  have hQrev_c : Q.reverse.IsChain (adjHybrid n ω1) :=
    List.isChain_reverse.mpr (hQc.imp fun _ _ h => adjHybrid_symm _ h)
  rcases List.append_of_mem (List.mem_reverse.mpr hv_in_Q) with ⟨R_pre, R_suf, hRsplit⟩
  have hR_pre_h : (R_pre ++ [v]).head? = some z := by
    cases R_pre with
    | nil =>
      have hvz : v = z := by rw [hRsplit] at hQrev_h; simpa using hQrev_h
      rw [hvz, tDist_self] at hH3_disjz; omega
    | cons r0 rs =>
      have : (r0 :: rs ++ v :: R_suf).head? = some z := by rwa [← hRsplit]
      simpa using this
  have hR_pre_l : (R_pre ++ [v]).getLast? = some v := by simp
  have hR_pre_c : (R_pre ++ [v]).IsChain (adjHybrid n ω1) := by
    have h1 : R_pre ++ v :: R_suf = (R_pre ++ [v]) ++ R_suf := by simp
    rw [hRsplit, h1] at hQrev_c
    exact (List.isChain_append.mp hQrev_c).1
  rcases path_first_hit (T := fun u => tDist u v ≤ 3) hR_pre_h hR_pre_l (by simp [tDist_self]) hR_pre_c with
    ⟨Pinf_rev, b, hPrpref, hPrh, hPrl, hb_le3, hPrnot, hPrc⟩
  have hPr_in_Q : ∀ x ∈ Pinf_rev, x ∈ Q := fun x hx => by
    have h1 := hPrpref.subset hx
    have h2 : x ∈ Q.reverse := by
      rw [hRsplit]
      rcases List.mem_append.mp h1 with h | h
      · exact List.mem_append_left _ h
      · simp at h; subst h; exact List.mem_append_right _ List.mem_cons_self
    exact List.mem_reverse.mp h2
  have hb_dist3 : tDist b v = 3 := by
    have hbz : z ≠ b := fun heq => by rw [← heq] at hb_le3; omega
    rcases list_prev_before_last hPrl hPrc ⟨z, List.mem_of_head? hPrh, hbz⟩ with
      ⟨prev, hpm, hpne, hpadj⟩
    have hgt : ¬ tDist prev v ≤ 3 := hPrnot prev hpm hpne
    have hstep := (tDist_step_adjT (w := v) (adjHybrid_le_adjT _ hpadj)).2
    omega
  let Pinf := Pinf_rev.reverse
  have hPinf_h : Pinf.head? = some b := by simp [Pinf, List.head?_reverse, hPrl]
  have hPinf_l : Pinf.getLast? = some z := by simp [Pinf, List.getLast?_reverse, hPrh]
  have hPinf_c : Pinf.IsChain (adjHybrid n ω1) :=
    List.isChain_reverse.mpr (hPrc.imp fun _ _ h => adjHybrid_symm _ h)
  have hPinf_not : ∀ x ∈ Pinf, x ≠ b → ¬ tDist x v ≤ 3 := fun x hx hne =>
    hPrnot x (List.mem_reverse.mp hx) hne
  have hP0_conn0 : ConnIn (adjHybrid n ω0) (box n) (siteOf n ω0) true (0, 0) a := by
    refine ⟨P0, hP0h, hP0l, fun x hx => ?_, hP0c.imp fun x y hxy => ?_⟩
    · have hxQ := hP0_in_Q x hx
      have hxbox := (hQm x hxQ).1
      have hxv : x ≠ v := by
        intro heq
        by_cases hxa : x = a
        · rw [← hxa, heq, tDist_self] at ha_dist3; omega
        · exact hP0not x hx hxa (by rw [heq, tDist_self]; omega)
      have hne : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h =>
        hxv (congrArg Subtype.val (Sum.inl.inj h))
      refine ⟨hxbox, ?_⟩
      rw [siteOf_mem _ hxbox]
      have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox] at h1
      simpa [ω0, ω1, hne] using h1
    · rcases hxy with hz' | ⟨hd, hk, hω1⟩
      · exact Or.inl hz'
      · exact Or.inr ⟨hd, hk, by simpa [ω0, ω1] using hω1⟩
  have hPinf_conn0 : ConnIn (adjHybrid n ω0) (box n) (siteOf n ω0) true b z := by
    refine ⟨Pinf, hPinf_h, hPinf_l, fun x hx => ?_, hPinf_c.imp fun x y hxy => ?_⟩
    · have hxQ := hPr_in_Q x (List.mem_reverse.mp hx)
      have hxbox := (hQm x hxQ).1
      have hxv : x ≠ v := by
        intro heq
        by_cases hxb : x = b
        · rw [← hxb, heq, tDist_self] at hb_dist3; omega
        · exact hPinf_not x hx hxb (by rw [heq, tDist_self]; omega)
      have hne : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h =>
        hxv (congrArg Subtype.val (Sum.inl.inj h))
      refine ⟨hxbox, ?_⟩
      rw [siteOf_mem _ hxbox]
      have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox] at h1
      simpa [ω0, ω1, hne] using h1
    · rcases hxy with hz' | ⟨hd, hk, hω1⟩
      · exact Or.inl hz'
      · exact Or.inr ⟨hd, hk, by simpa [ω0, ω1] using hω1⟩
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    exact hNoArm0 ⟨z, hz, connIn_trans hP0_conn0 hPinf_conn0⟩
  have hab_nz : ¬ adjZ2 a b := by
    intro hzab
    have habox : a ∈ box n := (h3_in_box hv ha_le3).1
    have hbbox : b ∈ box n := (h3_in_box hv hb_le3).1
    have ha0 : siteOf n ω0 a = true := by
      rcases hP0_conn0 with ⟨P, _, hPl, hPm, _⟩; exact (hPm a (List.mem_of_getLast? hPl)).2
    have hb0 : siteOf n ω0 b = true := by
      rcases hPinf_conn0 with ⟨P, hPh, _, hPm, _⟩; exact (hPm b (List.mem_of_head? hPh)).2
    exact hNoArm0 ⟨z, hz, connIn_trans hP0_conn0
      (connIn_trans (connIn_step habox hbbox ha0 hb0 (Or.inl hzab)) hPinf_conn0)⟩
  let a0 := a - v
  let b0 := b - v
  have ha0_d : tDist a0 (0, 0) = 3 := by rwa [tDist_sub_zero]
  have hb0_d : tDist b0 (0, 0) = 3 := by rwa [tDist_sub_zero]
  have hab0_ne : a0 ≠ b0 := fun h => hab_ne (sub_left_inj.mp h)
  have hab0_nz : ¬ adjZ2 a0 b0 := fun h => hab_nz (by
    have := (adjZ2_add a0 b0 v).mpr h
    simpa [a0, b0, sub_add_cancel] using this)
  have hspec := h3Witness_spec ha0_d hb0_d hab0_ne hab0_nz
  rcases hspec with ⟨hL0h, hR0l, hL0t, hR0d, hL0c, hR0c, ⟨u0, w0, hL0l, hR0h, hdiag0⟩, hsep0⟩
  let L := (h3Witness a0 b0).1.map (· + v)
  let R := (h3Witness a0 b0).2.map (· + v)
  have hLh : L.head? = some a := by simp [L, List.head?_map, hL0h, a0, sub_add_cancel]
  have hRl : R.getLast? = some b := by simp [R, List.getLast?_map, hR0l, b0, sub_add_cancel]
  let u_s := u0 + v
  let w_s := w0 + v
  have hLl : L.getLast? = some u_s := by simp [L, List.getLast?_map, hL0l, u_s]
  have hRh : R.head? = some w_s := by simp [R, List.head?_map, hR0h, w_s]
  have hdiag_s : adjDiag u_s w_s := (adjDiag_add u0 w0 v).mpr hdiag0
  have hLc : L.IsChain adjT := by
    rw [List.isChain_map]; exact hL0c.imp fun x y hxy => (adjT_add x y v).mpr hxy
  have hRc : R.IsChain adjT := by
    rw [List.isChain_map]; exact hR0c.imp fun x y hxy => (adjT_add x y v).mpr hxy
  have hL_dist : ∀ x ∈ L, tDist x v ≤ 3 ∧ (x ≠ a → tDist x v ≤ 2) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    have hdx : tDist (x0 + v) v = tDist x0 (0, 0) := by
      have : tDist (x0 + v) (0 + v) = tDist x0 (0, 0) := tDist_add_right x0 (0, 0) v
      simpa using this
    cases hL0eq : (h3Witness a0 b0).1 with
    | nil => simp [hL0eq] at hL0h
    | cons h0 t0 =>
      rw [hL0eq] at hL0h hx0 hL0t
      simp only [List.head?_cons, Option.some.injEq] at hL0h; subst hL0h
      rcases List.mem_cons.mp hx0 with rfl | hxt
      · refine ⟨by rw [hdx, ha0_d], fun hne => absurd (by simp [a0, sub_add_cancel]) hne⟩
      · have hle2 := hL0t x0 hxt
        exact ⟨by rw [hdx]; omega, fun _ => by rw [hdx]; exact hle2⟩
  have hR_dist : ∀ y ∈ R, tDist y v ≤ 3 ∧ (y ≠ b → tDist y v ≤ 2) := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
    have hdy : tDist (y0 + v) v = tDist y0 (0, 0) := by
      have : tDist (y0 + v) (0 + v) = tDist y0 (0, 0) := tDist_add_right y0 (0, 0) v
      simpa using this
    by_cases hyb : y0 = b0
    · subst hyb
      refine ⟨by rw [hdy, hb0_d], fun hne => absurd (by simp [b0, sub_add_cancel]) hne⟩
    ·
      have hyd : y0 ∈ (h3Witness a0 b0).2.dropLast := by
        have hR0ne : (h3Witness a0 b0).2 ≠ [] := by intro h; simp [h] at hR0l
        have hdrop := List.dropLast_append_getLast hR0ne
        have hgl : (h3Witness a0 b0).2.getLast hR0ne = b0 := by
          rw [List.getLast?_eq_some_getLast hR0ne] at hR0l; exact Option.some.inj hR0l
        rw [hgl] at hdrop
        rw [← hdrop] at hy0
        rcases List.mem_append.mp hy0 with h | h
        · exact h
        · simp at h; exact absurd h hyb
      have hle2 := hR0d y0 hyd
      exact ⟨by rw [hdy]; omega, fun _ => by rw [hdy]; exact hle2⟩
  have hsep : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ ¬ adjZ2 x y := by
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩
    rcases hsep0 x0 hx0 y0 hy0 with ⟨hne0, hnz0⟩
    exact ⟨fun h => hne0 (add_right_cancel h), fun h => hnz0 ((adjZ2_add x0 y0 v).mp h)⟩
  let e_key := diagKey u_s w_s
  have he_in_diag : e_key ∈ diagSites n ∧ tDist e_key v ≤ 3 ∧ tDist (e_key + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := by
    have hu_in_L : u_s ∈ L := List.mem_of_getLast? hLl
    have hw_in_R : w_s ∈ R := List.mem_of_head? hRh
    have hu3 : tDist u_s v ≤ 3 := (hL_dist u_s hu_in_L).1
    have hw3 : tDist w_s v ≤ 3 := (hR_dist w_s hw_in_R).1
    rcases diagKey_spec hdiag_s with ⟨hu, hw⟩ | ⟨hw, hu⟩
    · have h1 : tDist e_key v ≤ 3 := by dsimp only [e_key]; rwa [← hu]
      have h2 : tDist (e_key + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := by dsimp only [e_key]; rwa [← hw]
      exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
    · have h1 : tDist e_key v ≤ 3 := by dsimp only [e_key]; rwa [← hw]
      have h2 : tDist (e_key + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := by dsimp only [e_key]; rwa [← hu]
      exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
  let e_star : ↥(diagSites n) := ⟨e_key, he_in_diag.1⟩
  have he_ball : e_star ∈ diagBall n v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_in_diag.2.1, he_in_diag.2.2⟩
  let usedDiags : List Z2 := diagKeysOfList L ++ diagKeysOfList R
  let ω' : HybridV n → Bool := fun c =>
    if c ∈ modSet n v then
      match c with
      | Sum.inl u => decide (u.val ∈ L ∨ u.val ∈ R)
      | Sum.inr d => decide (d.val ∈ usedDiags)
    else ω c
  refine ⟨ω', e_star, he_ball, fun c hc => by simp [ω', hc], ?_, ?_⟩
  ·
    set ω'1 := @Function.update (HybridV n) (fun _ => Bool) (Classical.decEq _) ω' (Sum.inr e_star) true
    have hω'1_ne : ∀ c, c ≠ Sum.inr e_star → ω'1 c = ω' c := fun c hc =>
      @Function.update_of_ne _ _ (Classical.decEq _) _ _ hc _ _
    have hω'1_eq : ω'1 (Sum.inr e_star) = true :=
      @Function.update_self _ _ (Classical.decEq _) _ _ _
    have hω1_ne : ∀ c, c ≠ Sum.inl ⟨v, hvbox⟩ → ω1 c = ω c := fun c hc =>
      @Function.update_of_ne _ _ (Classical.decEq _) _ _ hc _ _
    have hdiag_not_mod : ∀ x y : Z2, adjDiag x y → (¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3) →
        ∀ hk : diagKey x y ∈ diagSites n, (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ∉ modSet n v := by
      intro x y hd hnot hk hm
      simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
      rcases hm with ⟨_, _, h⟩ | ⟨d, hdB, heq⟩
      · cases h
      · have hdk : d.val = diagKey x y := congrArg Subtype.val (Sum.inr.inj heq)
        have hcond := (Finset.mem_filter.mp hdB).2
        rw [hdk] at hcond
        rcases diagKey_spec hd with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · rcases hnot with h | h
          · exact h (hx ▸ hcond.1)
          · exact h (hy ▸ hcond.2)
        · rcases hnot with h | h
          · exact h (hx ▸ hcond.2)
          · exact h (hy ▸ hcond.1)
    have hP0_open : ConnIn (adjHybrid n ω'1) (box n) (siteOf n ω'1) true (0, 0) a := by
      refine ⟨P0, hP0h, hP0l, fun x hx => ?_, isChain_imp_of_mem hP0c fun x y hx hy hxy => ?_⟩
      · have hxQ := hP0_in_Q x hx
        have hxbox := (hQm x hxQ).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        have hne_e : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
        rw [hω'1_ne _ hne_e]
        dsimp only [ω']
        by_cases hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v
        · simp only [hm, ↓reduceIte, decide_eq_true_eq]
          have hxa : x = a := by
            by_contra hne
            have hgt := hP0not x hx hne
            simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨u, hu, heq⟩ | ⟨d, _, heq⟩
            · have hux : u.val = x := congrArg Subtype.val (Sum.inl.inj heq)
              exact hgt (hux ▸ (Finset.mem_filter.mp hu).2)
            · cases heq
          left; subst hxa; exact List.mem_of_head? hLh
        · simp only [hm, ↓reduceIte]
          have hxv : x ≠ v := by
            intro heq
            exact hm (Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨x, hxbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [heq, tDist_self]; omega⟩, rfl⟩))
          have hne_v : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h =>
            hxv (congrArg Subtype.val (Sum.inl.inj h))
          have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox, hω1_ne _ hne_v] at h1
          exact h1
      · rcases hxy with hz' | ⟨hd, hk, hω1⟩
        · exact Or.inl hz'
        · right; refine ⟨hd, hk, ?_⟩
          have hxy_ne : x ≠ y := by rintro rfl; rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hnot3 : ¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3 := by
            by_cases hxa : x = a
            · right; exact hP0not y hy (fun hya => hxy_ne (hxa.trans hya.symm))
            · left; exact hP0not x hx hxa
          have hnm := hdiag_not_mod x y hd hnot3 hk
          have hne_e : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ≠ Sum.inr e_star := fun h => by
            apply hnm
            rw [h]
            exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e_star, he_ball, rfl⟩)
          rw [hω'1_ne _ hne_e]
          simp only [ω', hnm, ↓reduceIte]
          rw [hω1_ne _ (by simp)] at hω1
          exact hω1
    have hPinf_open : ConnIn (adjHybrid n ω'1) (box n) (siteOf n ω'1) true b z := by
      refine ⟨Pinf, hPinf_h, hPinf_l, fun x hx => ?_, isChain_imp_of_mem hPinf_c fun x y hx hy hxy => ?_⟩
      · have hxQ := hPr_in_Q x (List.mem_reverse.mp hx)
        have hxbox := (hQm x hxQ).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        have hne_e : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
        rw [hω'1_ne _ hne_e]
        dsimp only [ω']
        by_cases hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v
        · simp only [hm, ↓reduceIte, decide_eq_true_eq]
          have hxb : x = b := by
            by_contra hne
            have hgt := hPinf_not x hx hne
            simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨u, hu, heq⟩ | ⟨d, _, heq⟩
            · have hux : u.val = x := congrArg Subtype.val (Sum.inl.inj heq)
              exact hgt (hux ▸ (Finset.mem_filter.mp hu).2)
            · cases heq
          right; subst hxb; exact List.mem_of_getLast? hRl
        · simp only [hm, ↓reduceIte]
          have hxv : x ≠ v := by
            intro heq
            exact hm (Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨x, hxbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [heq, tDist_self]; omega⟩, rfl⟩))
          have hne_v : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h =>
            hxv (congrArg Subtype.val (Sum.inl.inj h))
          have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox, hω1_ne _ hne_v] at h1
          exact h1
      · rcases hxy with hz' | ⟨hd, hk, hω1⟩
        · exact Or.inl hz'
        · right; refine ⟨hd, hk, ?_⟩
          have hxy_ne : x ≠ y := by rintro rfl; rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hnot3 : ¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3 := by
            by_cases hxb : x = b
            · right; exact hPinf_not y hy (fun hyb => hxy_ne (hxb.trans hyb.symm))
            · left; exact hPinf_not x hx hxb
          have hnm := hdiag_not_mod x y hd hnot3 hk
          have hne_e : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ≠ Sum.inr e_star := fun h => by
            apply hnm; rw [h]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e_star, he_ball, rfl⟩)
          rw [hω'1_ne _ hne_e]
          simp only [ω', hnm, ↓reduceIte]
          rw [hω1_ne _ (by simp)] at hω1
          exact hω1
    have hL_open : ConnIn (adjHybrid n ω'1) (box n) (siteOf n ω'1) true a u_s := by
      refine ⟨L, hLh, hLl, fun x hx => ?_, isChain_imp_of_mem (chain_uses_diagKeys hLc) fun x y hx hy hxy => ?_⟩
      · have hx3 := (hL_dist x hx).1
        have hxbox := (h3_in_box hv hx3).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        have hne_e : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
        have hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v :=
          Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨⟨x, hxbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩, rfl⟩)
        simp [ω'1, hne_e, ω', hm, hx]
      · rcases hxy with hz' | ⟨hd, hmem⟩
        · exact Or.inl hz'
        · have hx3 := (hL_dist x hx).1
          have hy3 := (hL_dist y hy).1
          have hk_d : diagKey x y ∈ diagSites n ∧
              tDist (diagKey x y) v ≤ 3 ∧ tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := by
            rcases diagKey_spec hd with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
            · have h1 : tDist (diagKey x y) v ≤ 3 := hx' ▸ hx3
              have h2 : tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := hy' ▸ hy3
              exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
            · have h1 : tDist (diagKey x y) v ≤ 3 := hy' ▸ hy3
              have h2 : tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := hx' ▸ hx3
              exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
          right; refine ⟨hd, hk_d.1, ?_⟩
          by_cases hde : (⟨diagKey x y, hk_d.1⟩ : ↥(diagSites n)) = e_star
          · rw [hde]; simp [ω'1]
          · have hne_e : (Sum.inr ⟨diagKey x y, hk_d.1⟩ : HybridV n) ≠ Sum.inr e_star := fun h =>
              hde (Sum.inr.inj h)
            have hm : (Sum.inr ⟨diagKey x y, hk_d.1⟩ : HybridV n) ∈ modSet n v :=
              Finset.mem_union_right _ (Finset.mem_map.mpr
                ⟨⟨diagKey x y, hk_d.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_d.2.1, hk_d.2.2⟩, rfl⟩)
            simp [ω'1, hne_e, ω', hm, usedDiags, hmem]
    have hR_open : ConnIn (adjHybrid n ω'1) (box n) (siteOf n ω'1) true w_s b := by
      refine ⟨R, hRh, hRl, fun x hx => ?_, isChain_imp_of_mem (chain_uses_diagKeys hRc) fun x y hx hy hxy => ?_⟩
      · have hx3 := (hR_dist x hx).1
        have hxbox := (h3_in_box hv hx3).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        have hne_e : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
        have hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v :=
          Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨⟨x, hxbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩, rfl⟩)
        simp [ω'1, hne_e, ω', hm, hx]
      · rcases hxy with hz' | ⟨hd, hmem⟩
        · exact Or.inl hz'
        · have hx3 := (hR_dist x hx).1
          have hy3 := (hR_dist y hy).1
          have hk_d : diagKey x y ∈ diagSites n ∧
              tDist (diagKey x y) v ≤ 3 ∧ tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := by
            rcases diagKey_spec hd with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
            · have h1 : tDist (diagKey x y) v ≤ 3 := hx' ▸ hx3
              have h2 : tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := hy' ▸ hy3
              exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
            · have h1 : tDist (diagKey x y) v ≤ 3 := hy' ▸ hy3
              have h2 : tDist (diagKey x y + ((1 : ℤ), (-1 : ℤ))) v ≤ 3 := hx' ▸ hx3
              exact ⟨Finset.mem_filter.mpr ⟨(h3_in_box hv h1).1, (h3_in_box hv h2).1⟩, h1, h2⟩
          right; refine ⟨hd, hk_d.1, ?_⟩
          by_cases hde : (⟨diagKey x y, hk_d.1⟩ : ↥(diagSites n)) = e_star
          · rw [hde]; simp [ω'1]
          · have hne_e : (Sum.inr ⟨diagKey x y, hk_d.1⟩ : HybridV n) ≠ Sum.inr e_star := fun h =>
              hde (Sum.inr.inj h)
            have hm : (Sum.inr ⟨diagKey x y, hk_d.1⟩ : HybridV n) ∈ modSet n v :=
              Finset.mem_union_right _ (Finset.mem_map.mpr
                ⟨⟨diagKey x y, hk_d.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_d.2.1, hk_d.2.2⟩, rfl⟩)
            simp [ω'1, hne_e, ω', hm, usedDiags, hmem]
    have hstep_uw : ConnIn (adjHybrid n ω'1) (box n) (siteOf n ω'1) true u_s w_s := by
      have hubox : u_s ∈ box n := (h3_in_box hv (hL_dist u_s (List.mem_of_getLast? hLl)).1).1
      have hwbox : w_s ∈ box n := (h3_in_box hv (hR_dist w_s (List.mem_of_head? hRh)).1).1
      have hu_open : siteOf n ω'1 u_s = true := by
        rcases hL_open with ⟨P, _, hPl', hPm', _⟩; exact (hPm' u_s (List.mem_of_getLast? hPl')).2
      have hw_open : siteOf n ω'1 w_s = true := by
        rcases hR_open with ⟨P, hPh', _, hPm', _⟩; exact (hPm' w_s (List.mem_of_head? hPh')).2
      refine connIn_step hubox hwbox hu_open hw_open (Or.inr ⟨hdiag_s, he_in_diag.1, ?_⟩)
      change ω'1 (Sum.inr e_star) = true
      simp [ω'1]
    exact ⟨z, hz, connIn_trans hP0_open (connIn_trans hL_open (connIn_trans hstep_uw (connIn_trans hR_open hPinf_open)))⟩
  ·
    set ω'0 := @Function.update (HybridV n) (fun _ => Bool) (Classical.decEq _) ω' (Sum.inr e_star) false
    have hω'0_ne : ∀ c, c ≠ Sum.inr e_star → ω'0 c = ω' c := fun c hc =>
      @Function.update_of_ne _ _ (Classical.decEq _) _ _ hc _ _
    have hω'0_eq : ω'0 (Sum.inr e_star) = false :=
      @Function.update_self _ _ (Classical.decEq _) _ _ _
    have hω1_ne : ∀ c, c ≠ Sum.inl ⟨v, hvbox⟩ → ω1 c = ω c := fun c hc =>
      @Function.update_of_ne _ _ (Classical.decEq _) _ _ hc _ _
    let ω_base : HybridV n → Bool := fun c =>
      if c ∈ modSet n v then
        match c with
        | Sum.inl u => decide (u.val = a ∨ u.val = b)
        | Sum.inr _ => false
      else ω c
    have hbase_le_ω0 : ∀ c, ω_base c = true → ω0 c = true := by
      intro c hc
      by_cases hm : c ∈ modSet n v
      · simp only [ω_base, hm, ↓reduceIte] at hc
        cases c with
        | inr d => cases hc
        | inl u =>
          simp only [decide_eq_true_eq] at hc
          rcases hc with hua | hub
          · have ha0 : siteOf n ω0 a = true := by
              rcases hP0_conn0 with ⟨P, _, hPl', hPm', _⟩; exact (hPm' a (List.mem_of_getLast? hPl')).2
            have hu_eq : u = ⟨a, (h3_in_box hv ha_le3).1⟩ := Subtype.ext hua
            rw [hu_eq]; rwa [siteOf_mem _ (h3_in_box hv ha_le3).1] at ha0
          · have hb0 : siteOf n ω0 b = true := by
              rcases hPinf_conn0 with ⟨P, hPh', _, hPm', _⟩; exact (hPm' b (List.mem_of_head? hPh')).2
            have hu_eq : u = ⟨b, (h3_in_box hv hb_le3).1⟩ := Subtype.ext hub
            rw [hu_eq]; rwa [siteOf_mem _ (h3_in_box hv hb_le3).1] at hb0
      · simp only [ω_base, hm, ↓reduceIte] at hc
        have hne_v : c ≠ Sum.inl ⟨v, hvbox⟩ := fun h => by
          apply hm; rw [h]
          exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨⟨v, hvbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tDist_self]⟩, rfl⟩)
        simpa [ω0, hne_v] using hc
    have hno_base : ¬ armHybrid n ω_base :=
      fun h => hNoArm0 (armHybrid_increasing n ω_base ω0 hbase_le_ω0 h)
    have hdiag_not_mod : ∀ x y : Z2, adjDiag x y → (¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3) →
        ∀ hk : diagKey x y ∈ diagSites n, (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ∉ modSet n v := by
      intro x y hd hnot hk hm
      simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
      rcases hm with ⟨_, _, h⟩ | ⟨d, hdB, heq⟩
      · cases h
      · have hdk : d.val = diagKey x y := congrArg Subtype.val (Sum.inr.inj heq)
        have hcond := (Finset.mem_filter.mp hdB).2
        rw [hdk] at hcond
        rcases diagKey_spec hd with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · rcases hnot with h | h
          · exact h (hx ▸ hcond.1)
          · exact h (hy ▸ hcond.2)
        · rcases hnot with h | h
          · exact h (hx ▸ hcond.2)
          · exact h (hy ▸ hcond.1)
    have hP0_base : ConnIn (adjHybrid n ω_base) (box n) (siteOf n ω_base) true (0, 0) a := by
      refine ⟨P0, hP0h, hP0l, fun x hx => ?_, isChain_imp_of_mem hP0c fun x y hx hy hxy => ?_⟩
      · have hxQ := hP0_in_Q x hx
        have hxbox := (hQm x hxQ).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        by_cases hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v
        · have hxa : x = a := by
            by_contra hne
            have hgt := hP0not x hx hne
            simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
            · have hux : u.val = x := congrArg Subtype.val (Sum.inl.inj heq)
              exact hgt (hux ▸ (Finset.mem_filter.mp hu).2)
            · cases heq
          dsimp only [ω_base]; rw [if_pos hm]; simp [hxa]
        · have hne_v : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h => by
            apply hm; rw [h]
            exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨v, hvbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tDist_self]⟩, rfl⟩)
          have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox, hω1_ne _ hne_v] at h1
          simp only [ω_base, hm, ↓reduceIte]
          exact h1
      · rcases hxy with hz' | ⟨hd, hk, hω1⟩
        · exact Or.inl hz'
        · right; refine ⟨hd, hk, ?_⟩
          have hxy_ne : x ≠ y := by rintro rfl; rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hnot3 : ¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3 := by
            by_cases hxa : x = a
            · right; exact hP0not y hy (fun hya => hxy_ne (hxa.trans hya.symm))
            · left; exact hP0not x hx hxa
          have hnm := hdiag_not_mod x y hd hnot3 hk
          simp only [ω_base, hnm, ↓reduceIte]
          rw [hω1_ne _ (by simp)] at hω1
          exact hω1
    have hPinf_base : ConnIn (adjHybrid n ω_base) (box n) (siteOf n ω_base) true b z := by
      refine ⟨Pinf, hPinf_h, hPinf_l, fun x hx => ?_, isChain_imp_of_mem hPinf_c fun x y hx hy hxy => ?_⟩
      · have hxQ := hPr_in_Q x (List.mem_reverse.mp hx)
        have hxbox := (hQm x hxQ).1
        refine ⟨hxbox, ?_⟩
        rw [siteOf_mem _ hxbox]
        by_cases hm : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ∈ modSet n v
        · have hxb : x = b := by
            by_contra hne
            have hgt := hPinf_not x hx hne
            simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
            · have hux : u.val = x := congrArg Subtype.val (Sum.inl.inj heq)
              exact hgt (hux ▸ (Finset.mem_filter.mp hu).2)
            · cases heq
          dsimp only [ω_base]; rw [if_pos hm]; simp [hxb]
        · have hne_v : (Sum.inl ⟨x, hxbox⟩ : HybridV n) ≠ Sum.inl ⟨v, hvbox⟩ := fun h => by
            apply hm; rw [h]
            exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨v, hvbox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tDist_self]⟩, rfl⟩)
          have h1 := (hQm x hxQ).2; rw [siteOf_mem _ hxbox, hω1_ne _ hne_v] at h1
          simp only [ω_base, hm, ↓reduceIte]
          exact h1
      · rcases hxy with hz' | ⟨hd, hk, hω1⟩
        · exact Or.inl hz'
        · right; refine ⟨hd, hk, ?_⟩
          have hxy_ne : x ≠ y := by rintro rfl; rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hnot3 : ¬ tDist x v ≤ 3 ∨ ¬ tDist y v ≤ 3 := by
            by_cases hxb : x = b
            · right; exact hPinf_not y hy (fun hyb => hxy_ne (hxb.trans hyb.symm))
            · left; exact hPinf_not x hx hxb
          have hnm := hdiag_not_mod x y hd hnot3 hk
          simp only [ω_base, hnm, ↓reduceIte]
          rw [hω1_ne _ (by simp)] at hω1
          exact hω1
    intro ⟨z', hz', W, hWh, hWl, hWm, hWc⟩
    let C0 : Finset Z2 := (box n).filter (fun x => ConnIn (adjHybrid n ω_base) (box n) (siteOf n ω_base) true (0, 0) x)
    let Side0 : Finset Z2 := C0 ∪ L.toFinset
    have h0_in_C0 : ((0 : ℤ), (0 : ℤ)) ∈ C0 := by
      have h0open : siteOf n ω_base (0, 0) = true := by
        rcases hP0_base with ⟨P, hPh', _, hPm', _⟩; exact (hPm' (0, 0) (List.mem_of_head? hPh')).2
      exact Finset.mem_filter.mpr ⟨zero_mem_box n, connIn_refl (zero_mem_box n) h0open⟩
    have ha_in_C0 : a ∈ C0 := Finset.mem_filter.mpr ⟨(h3_in_box hv ha_le3).1, hP0_base⟩
    have hb_not_C0 : b ∉ C0 := fun hbC =>
      hno_base ⟨z, hz, connIn_trans (Finset.mem_filter.mp hbC).2 hPinf_base⟩
    have h0_Side0 : ((0 : ℤ), (0 : ℤ)) ∈ Side0 := Finset.mem_union_left _ h0_in_C0
    have hz'_not_Side0 : z' ∉ Side0 := by
      intro hzS
      rcases Finset.mem_union.mp hzS with hzC | hzL
      · exact hno_base ⟨z', hz', (Finset.mem_filter.mp hzC).2⟩
      · exact (h3_in_box hv (hL_dist z' (List.mem_toFinset.mp hzL)).1).2.2 hz'
    rcases path_first_exit hWh hWl h0_Side0 hz'_not_Side0 hWc with
      ⟨_, _, x, y, hWeq, _, hP1l, _, hxS, hyS, hExy, _, _⟩
    have hxW : x ∈ W := by rw [hWeq]; exact List.mem_append_left _ (List.mem_of_getLast? hP1l)
    have hyW : y ∈ W := by rw [hWeq]; exact List.mem_append_right _ List.mem_cons_self
    have hxbox := (hWm x hxW).1
    have hybox := (hWm y hyW).1
    have hxopen := (hWm x hxW).2
    have hyopen := (hWm y hyW).2
    have hH3_open_ω'0 : ∀ u : Z2, tDist u v ≤ 3 → siteOf n ω'0 u = true → u ∈ L ∨ u ∈ R := by
      intro u hu3 hopen
      have hubox := (h3_in_box hv hu3).1
      rw [siteOf_mem _ hubox] at hopen
      have hne_e : (Sum.inl ⟨u, hubox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
      have hm : (Sum.inl ⟨u, hubox⟩ : HybridV n) ∈ modSet n v :=
        Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨u, hubox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩, rfl⟩)
      simpa [ω'0, hne_e, ω', hm] using hopen
    have hH2_not_C0 : ∀ u : Z2, tDist u v ≤ 2 → u ∉ C0 := by
      intro u hu2 huC
      rcases (Finset.mem_filter.mp huC).2 with ⟨P, _, hPl', hPm', _⟩
      have huopen := (hPm' u (List.mem_of_getLast? hPl')).2
      have hu3 : tDist u v ≤ 3 := by omega
      have hubox : u ∈ box n := (h3_in_box hv hu3).1
      rw [siteOf_mem _ hubox] at huopen
      have hm : (Sum.inl ⟨u, hubox⟩ : HybridV n) ∈ modSet n v :=
        Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨u, hubox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩, rfl⟩)
      simp only [ω_base, hm, ↓reduceIte, decide_eq_true_eq] at huopen
      rcases huopen with rfl | rfl <;> omega
    have hR_not_Side0 : ∀ u ∈ R, u ∉ Side0 := by
      intro u huR huS
      rcases Finset.mem_union.mp huS with huC | huL
      · by_cases hub : u = b
        · exact hb_not_C0 (hub ▸ huC)
        · exact hH2_not_C0 u ((hR_dist u huR).2 hub) huC
      · exact (hsep u (List.mem_toFinset.mp huL) u huR).1 rfl
    have hy_not_L : y ∉ L := fun hyL => hyS (Finset.mem_union_right _ (List.mem_toFinset.mpr hyL))
    by_cases hH2 : tDist x v ≤ 2 ∨ tDist y v ≤ 2
    ·
      have hTxy := adjHybrid_le_adjT _ hExy
      have hstep := tDist_step_adjT (w := v) hTxy
      have hx3 : tDist x v ≤ 3 := by omega
      have hy3 : tDist y v ≤ 3 := by omega
      have hxLR := hH3_open_ω'0 x hx3 hxopen
      have hyLR := hH3_open_ω'0 y hy3 hyopen
      have hxL : x ∈ L := hxLR.resolve_right (fun hxR => hR_not_Side0 x hxR hxS)
      have hyR : y ∈ R := hyLR.resolve_left hy_not_L
      rcases hExy with hz' | ⟨hd, hk, hω'0⟩
      · exact (hsep x hxL y hyR).2 hz'
      · have hdb : (⟨diagKey x y, hk⟩ : ↥(diagSites n)) ∈ diagBall n v := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases diagKey_spec hd with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
          · exact ⟨by dsimp only; rwa [← hx'], by dsimp only; rwa [← hy']⟩
          · exact ⟨by dsimp only; rwa [← hy'], by dsimp only; rwa [← hx']⟩
        have hne_e : (⟨diagKey x y, hk⟩ : ↥(diagSites n)) ≠ e_star := by
          intro heq; rw [heq, hω'0_eq] at hω'0; cases hω'0
        have hne_e' : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ≠ Sum.inr e_star := fun h =>
          hne_e (Sum.inr.inj h)
        have hm : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ∈ modSet n v :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨diagKey x y, hk⟩, hdb, rfl⟩)
        rw [hω'0_ne _ hne_e'] at hω'0
        simp only [ω', hm, ↓reduceIte, decide_eq_true_eq] at hω'0
        rcases List.mem_append.mp hω'0 with hLdiag | hRdiag
        · rcases mem_diagKeysOfList hLdiag with ⟨p, q, hpL, hqL, hpq, heqk⟩
          rcases diagKey_eq_iff hd hpq heqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy_not_L hqL
          · exact hy_not_L hpL
        · rcases mem_diagKeysOfList hRdiag with ⟨p, q, hpR, hqR, hpq, heqk⟩
          rcases diagKey_eq_iff hd hpq heqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hR_not_Side0 x hpR hxS
          · exact hR_not_Side0 x hqR hxS
    ·
      push Not at hH2
      have hx_in_C0 : x ∈ C0 := by
        rcases Finset.mem_union.mp hxS with hxC | hxL
        · exact hxC
        · have hxa : x = a := by
            by_contra hne
            have := (hL_dist x (List.mem_toFinset.mp hxL)).2 hne
            omega
          exact hxa ▸ ha_in_C0
      have hy_base_open : siteOf n ω_base y = true := by
        rw [siteOf_mem _ hybox]
        by_cases hy3 : tDist y v ≤ 3
        · have hyLR := hH3_open_ω'0 y hy3 hyopen
          have hyR : y ∈ R := hyLR.resolve_left hy_not_L
          have hyb : y = b := by
            by_contra hne
            have := (hR_dist y hyR).2 hne
            omega
          have hm : (Sum.inl ⟨y, hybox⟩ : HybridV n) ∈ modSet n v :=
            Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨y, hybox⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy3⟩, rfl⟩)
          dsimp only [ω_base]; rw [if_pos hm]; simp [hyb]
        · have hnm : (Sum.inl ⟨y, hybox⟩ : HybridV n) ∉ modSet n v := by
            intro hm
            simp only [modSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hm
            rcases hm with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
            · have huy : u.val = y := congrArg Subtype.val (Sum.inl.inj heq)
              exact hy3 (huy ▸ (Finset.mem_filter.mp hu).2)
            · cases heq
          have hne_e : (Sum.inl ⟨y, hybox⟩ : HybridV n) ≠ Sum.inr e_star := by simp
          rw [siteOf_mem _ hybox, hω'0_ne _ hne_e] at hyopen
          simp only [ω', hnm, ↓reduceIte] at hyopen
          simp only [ω_base, hnm, ↓reduceIte]
          exact hyopen
      have hx_base_open : siteOf n ω_base x = true := by
        rcases (Finset.mem_filter.mp hx_in_C0).2 with ⟨P, _, hPl', hPm', _⟩
        exact (hPm' x (List.mem_of_getLast? hPl')).2
      have hExy_base : adjHybrid n ω_base x y := by
        rcases hExy with hz' | ⟨hd, hk, hω'0⟩
        · exact Or.inl hz'
        · by_cases hm : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ∈ modSet n v
          ·
            have hne_e : (⟨diagKey x y, hk⟩ : ↥(diagSites n)) ≠ e_star := by
              intro heq; rw [heq, hω'0_eq] at hω'0; cases hω'0
            have hne_e' : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ≠ Sum.inr e_star := fun h =>
              hne_e (Sum.inr.inj h)
            rw [hω'0_ne _ hne_e'] at hω'0
            simp only [ω', hm, ↓reduceIte, decide_eq_true_eq] at hω'0
            exfalso
            rcases List.mem_append.mp hω'0 with hLdiag | hRdiag
            · rcases mem_diagKeysOfList hLdiag with ⟨p, q, hpL, hqL, hpq, heqk⟩
              rcases diagKey_eq_iff hd hpq heqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hy_not_L hqL
              · exact hy_not_L hpL
            · rcases mem_diagKeysOfList hRdiag with ⟨p, q, hpR, hqR, hpq, heqk⟩
              rcases diagKey_eq_iff hd hpq heqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hR_not_Side0 x hpR hxS
              · exact hR_not_Side0 x hqR hxS
          · right; refine ⟨hd, hk, ?_⟩
            have hne_e : (Sum.inr ⟨diagKey x y, hk⟩ : HybridV n) ≠ Sum.inr e_star := fun h => by
              apply hm; rw [h]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e_star, he_ball, rfl⟩)
            rw [hω'0_ne _ hne_e] at hω'0
            simp only [ω', hm, ↓reduceIte] at hω'0
            simp only [ω_base, hm, ↓reduceIte]
            exact hω'0
      have hy_in_C0 : y ∈ C0 :=
        Finset.mem_filter.mpr ⟨hybox, connIn_trans (Finset.mem_filter.mp hx_in_C0).2
          (connIn_step hxbox hybox hx_base_open hy_base_open hExy_base)⟩
      exact hyS (Finset.mem_union_left _ hy_in_C0)
private lemma ag_pivotal_ineq (n : ℕ) {t s : ℝ}
    (ht : 1 / 2 ≤ t ∧ t ≤ 3 / 4) (hs : 1 / 4 ≤ s ∧ s ≤ 3 / 4) :
    cAG * ∑ v : ↥(box n), (if v.val ∈ interiorI n then
        prob (pTS n t s) (Pivotal (armHybrid n) (Sum.inl v)) else 0) ≤
      ∑ e : ↥(diagSites n), prob (pTS n t s) (Pivotal (armHybrid n) (Sum.inr e)) := by
  let p := pTS n t s
  have hp_bounds : ∀ c : HybridV n, 1 / 4 ≤ p c ∧ p c ≤ 3 / 4 := by
    intro c
    cases c with
    | inl v =>
      dsimp only [p, pTS]
      split_ifs <;> constructor <;> linarith
    | inr e => exact hs
  have hp01 : ∀ c : HybridV n, 0 ≤ p c ∧ p c ≤ 1 := fun c =>
    ⟨by linarith [(hp_bounds c).1], by linarith [(hp_bounds c).2]⟩
  have hwt_ratio : ∀ (M : Finset (HybridV n)) (ω ω' : HybridV n → Bool),
      (∀ c, c ∉ M → ω c = ω' c) → wt p ω ≤ (3 : ℝ) ^ M.card * wt p ω' := by
    intro M ω ω' hagree
    unfold wt
    rw [← Finset.prod_mul_prod_compl M (fun c => if ω c then p c else 1 - p c),
        ← Finset.prod_mul_prod_compl M (fun c => if ω' c then p c else 1 - p c)]
    have hcomp_eq : ∏ c ∈ Mᶜ, (if ω c then p c else 1 - p c) =
        ∏ c ∈ Mᶜ, (if ω' c then p c else 1 - p c) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      rw [hagree c (Finset.mem_compl.mp hc)]
    rw [hcomp_eq, ← mul_assoc]
    have hcomp_nn : 0 ≤ ∏ c ∈ Mᶜ, (if ω' c then p c else 1 - p c) :=
      Finset.prod_nonneg fun c _ => by
        cases ω' c <;> simp [(hp01 c).1, sub_nonneg.mpr (hp01 c).2]
    refine mul_le_mul_of_nonneg_right ?_ hcomp_nn
    have h3 : (3 : ℝ) ^ M.card * ∏ c ∈ M, (if ω' c then p c else 1 - p c) =
        ∏ c ∈ M, (3 * (if ω' c then p c else 1 - p c)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [h3]
    refine Finset.prod_le_prod (fun c _ => by cases ω c <;> simp [(hp01 c).1, sub_nonneg.mpr (hp01 c).2])
      fun c _ => ?_
    have hcb := hp_bounds c
    cases ω c <;> cases ω' c <;> simp <;> linarith
  have hper_v : ∀ v : ↥(box n), v.val ∈ interiorI n →
      prob p (Pivotal (armHybrid n) (Sum.inl v)) ≤
        (6 : ℝ) ^ 67 * ∑ e ∈ diagBall n v.val, prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
    intro v hvI
    let PivV := Finset.univ.filter (Pivotal (armHybrid n) (Sum.inl v))
    let Targ := Finset.univ.filter (fun ω' : HybridV n → Bool =>
      ∃ e ∈ diagBall n v.val, Pivotal (armHybrid n) (Sum.inr e) ω')
    let Φ : (HybridV n → Bool) → (HybridV n → Bool) := fun ω =>
      if h : Pivotal (armHybrid n) (Sum.inl v) ω then
        (ag_local_pivot hvI v.property ω h).choose
      else ω
    have hΦ_mem : ∀ ω ∈ PivV, Φ ω ∈ Targ := by
      intro ω hω
      have hpiv := (Finset.mem_filter.mp hω).2
      have hspec := (ag_local_pivot hvI v.property ω hpiv).choose_spec
      rcases hspec with ⟨e, he, _, hpe⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, by simpa [Φ, hpiv] using hpe⟩
    have hΦ_agree : ∀ ω ∈ PivV, ∀ c, c ∉ modSet n v.val → Φ ω c = ω c := by
      intro ω hω c hc
      have hpiv := (Finset.mem_filter.mp hω).2
      have hspec := (ag_local_pivot hvI v.property ω hpiv).choose_spec
      rcases hspec with ⟨_, _, hagree, _⟩
      dsimp only [Φ]
      rw [dif_pos hpiv]
      exact hagree c hc
    have hfiber : ∀ ω' : HybridV n → Bool,
        (PivV.filter (fun ω => Φ ω = ω')).card ≤ 2 ^ 67 := by
      intro ω'
      let F := PivV.filter (fun ω => Φ ω = ω')
      have hinj : Set.InjOn (fun ω (c : ↥(modSet n v.val)) => ω c.val) (F : Set (HybridV n → Bool)) := by
        intro ω₁ h1 ω₂ h2 heq
        funext c
        by_cases hm : c ∈ modSet n v.val
        · exact congrFun heq ⟨c, hm⟩
        · have h1' := Finset.mem_filter.mp h1
          have h2' := Finset.mem_filter.mp h2
          rw [← hΦ_agree ω₁ h1'.1 c hm, ← hΦ_agree ω₂ h2'.1 c hm, h1'.2, h2'.2]
      calc F.card
          = (F.image (fun ω (c : ↥(modSet n v.val)) => ω c.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (↥(modSet n v.val) → Bool) := Finset.card_le_univ _
        _ = 2 ^ (modSet n v.val).card := by simp [Fintype.card_bool]
        _ ≤ 2 ^ 67 := Nat.pow_le_pow_right (by norm_num) (card_modSet_le n v.val)
    have hM3 : (3 : ℝ) ^ (modSet n v.val).card ≤ (3 : ℝ) ^ 67 :=
      pow_le_pow_right₀ (by norm_num) (card_modSet_le n v.val)
    have hsum1 : prob p (Pivotal (armHybrid n) (Sum.inl v)) ≤
        (3 : ℝ) ^ 67 * ∑ ω ∈ PivV, wt p (Φ ω) := by
      have hprob_eq : prob p (Pivotal (armHybrid n) (Sum.inl v)) = ∑ ω ∈ PivV, wt p ω := by
        unfold prob
        trans (∑ ω ∈ (Finset.univ : Finset (HybridV n → Bool)),
            if Pivotal (armHybrid n) (Sum.inl v) ω then wt p ω else 0)
        · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
        · rw [← Finset.sum_filter]
      rw [hprob_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have h1 := hwt_ratio (modSet n v.val) ω (Φ ω) (fun c hc => (hΦ_agree ω hω c hc).symm)
      have h2 : (3 : ℝ) ^ (modSet n v.val).card * wt p (Φ ω) ≤ (3 : ℝ) ^ 67 * wt p (Φ ω) :=
        mul_le_mul_of_nonneg_right hM3 (wt_nonneg hp01 _)
      linarith
    have hsum2 : ∑ ω ∈ PivV, wt p (Φ ω) ≤ (2 : ℝ) ^ 67 * ∑ ω' ∈ Targ, wt p ω' := by
      rw [← Finset.sum_fiberwise_of_maps_to hΦ_mem]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ => ?_
      have hconst : ∑ ω ∈ PivV.filter (fun ω => Φ ω = ω'), wt p (Φ ω) =
          ((PivV.filter (fun ω => Φ ω = ω')).card : ℝ) * wt p ω' := by
        calc ∑ ω ∈ PivV.filter (fun ω => Φ ω = ω'), wt p (Φ ω)
            = ∑ ω ∈ PivV.filter (fun ω => Φ ω = ω'), wt p ω' :=
              Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
          _ = ((PivV.filter (fun ω => Φ ω = ω')).card : ℝ) * wt p ω' := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg hp01 ω')
      exact_mod_cast hfiber ω'
    have hsum3 : ∑ ω' ∈ Targ, wt p ω' ≤ ∑ e ∈ diagBall n v.val, prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
      have hrew : ∑ ω' ∈ Targ, wt p ω' =
          prob p (fun ω' => ∃ e ∈ diagBall n v.val, Pivotal (armHybrid n) (Sum.inr e) ω') := by
        unfold prob
        rw [Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun ω' _ => by
          by_cases h : ∃ e ∈ diagBall n v.val, Pivotal (armHybrid n) (Sum.inr e) ω'
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
      rw [hrew]
      exact prob_exists_finset_le (diagBall n v.val) hp01 _
    have h6 : (3 : ℝ) ^ 67 * (2 : ℝ) ^ 67 = (6 : ℝ) ^ 67 := by
      rw [← mul_pow]; norm_num
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ 67 := by positivity
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ 67 := by positivity
    calc prob p (Pivotal (armHybrid n) (Sum.inl v))
        ≤ (3 : ℝ) ^ 67 * ∑ ω ∈ PivV, wt p (Φ ω) := hsum1
      _ ≤ (3 : ℝ) ^ 67 * ((2 : ℝ) ^ 67 * ∑ ω' ∈ Targ, wt p ω') := mul_le_mul_of_nonneg_left hsum2 h3nn
      _ = (6 : ℝ) ^ 67 * ∑ ω' ∈ Targ, wt p ω' := by rw [← mul_assoc, h6]
      _ ≤ (6 : ℝ) ^ 67 * ∑ e ∈ diagBall n v.val, prob p (Pivotal (armHybrid n) (Sum.inr e)) :=
          mul_le_mul_of_nonneg_left hsum3 (by positivity)
  have hsum_all : ∑ v : ↥(box n), (if v.val ∈ interiorI n then
        prob p (Pivotal (armHybrid n) (Sum.inl v)) else 0) ≤
      (6 : ℝ) ^ 67 * (37 : ℝ) * ∑ e : ↥(diagSites n), prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
    calc ∑ v : ↥(box n), (if v.val ∈ interiorI n then prob p (Pivotal (armHybrid n) (Sum.inl v)) else 0)
        ≤ ∑ v : ↥(box n), ((6 : ℝ) ^ 67 * ∑ e ∈ diagBall n v.val, prob p (Pivotal (armHybrid n) (Sum.inr e))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hvI : v.val ∈ interiorI n
          · simp only [hvI, ↓reduceIte]; exact hper_v v hvI
          · simp only [hvI, ↓reduceIte]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => prob_nonneg hp01 _)
      _ = (6 : ℝ) ^ 67 * ∑ v : ↥(box n), ∑ e ∈ diagBall n v.val, prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
          rw [← Finset.mul_sum]
      _ = (6 : ℝ) ^ 67 * ∑ e : ↥(diagSites n),
            ((Finset.univ.filter (fun v : ↥(box n) => e ∈ diagBall n v.val)).card : ℝ) *
              prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
          congr 1
          trans (∑ v : ↥(box n), ∑ e : ↥(diagSites n),
              if e ∈ diagBall n v.val then prob p (Pivotal (armHybrid n) (Sum.inr e)) else 0)
          · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 : ℝ) ^ 67 * ∑ e : ↥(diagSites n), (37 : ℝ) * prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg hp01 _)
          have hcard : (Finset.univ.filter (fun v : ↥(box n) => e ∈ diagBall n v.val)).card ≤ 37 := by
            have hsub : Finset.univ.filter (fun v : ↥(box n) => e ∈ diagBall n v.val) ⊆ siteBall n e.val := by
              intro v hv
              have heB := (Finset.mem_filter.mp hv).2
              have h1 := (Finset.mem_filter.mp heB).2.1
              rw [tDist_symm] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            exact le_trans (Finset.card_le_card hsub) (card_siteBall_le n e.val)
          exact_mod_cast hcard
      _ = (6 : ℝ) ^ 67 * (37 : ℝ) * ∑ e : ↥(diagSites n), prob p (Pivotal (armHybrid n) (Sum.inr e)) := by
          rw [← Finset.mul_sum, mul_assoc]
  unfold cAG
  have hden : (0 : ℝ) < (37 : ℝ) * (6 : ℝ) ^ 67 := by positivity
  rw [one_div, inv_mul_le_iff₀ hden]
  linarith
private lemma gTS_zero_ge_thetaZ2 (n : ℕ) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 3 / 4) :
    thetaZ2 n t ≤ gTS n t 0 := by
  let qS : ↥(box n) → ℝ := fun v => if v.val ∈ interiorI n then t else (3 / 4 : ℝ)
  have hge : prob (fun _ : ↥(box n) => t) (fun ω => armBox n (extOf (box n) ω)) ≤
      prob qS (fun ω => armBox n (extOf (box n) ω)) := by
    refine prob_mono_p (fun _ => ⟨ht.1, by linarith⟩)
      (fun v => by dsimp only [qS]; split_ifs <;> constructor <;> linarith)
      (fun v => by dsimp only [qS]; split_ifs <;> linarith) ?_
    intro ω₁ ω₂ hle h1
    exact armBox_increasing n _ _ (fun y hy => by
      by_cases hyn : y ∈ box n
      · rw [extOf_mem _ hyn] at hy ⊢; exact hle ⟨y, hyn⟩ hy
      · simp [extOf, hyn] at hy) h1
  refine le_trans hge ?_
  apply le_of_eq
  let e : (HybridV n → Bool) ≃ (↥(box n) → Bool) × (↥(diagSites n) → Bool) :=
    { toFun := fun ω => (fun v => ω (Sum.inl v), fun d => ω (Sum.inr d))
      invFun := fun p c => Sum.elim p.1 p.2 c
      left_inv := fun ω => by funext c; cases c <;> rfl
      right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
  unfold gTS prob
  symm
  trans (∑ x : (↥(box n) → Bool) × (↥(diagSites n) → Bool),
      if armHybrid n (e.symm x) then wt (pTS n t 0) (e.symm x) else 0)
  · refine Finset.sum_bij (fun ω _ => e ω) (fun _ _ => by simp)
      (fun ω₁ _ ω₂ _ h => e.injective h)
      (fun x _ => ⟨e.symm x, by simp, e.apply_symm_apply x⟩)
      (fun ω _ => by rw [e.symm_apply_apply])
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext; simp) fun ωS _ => ?_
  let ωD0 : ↥(diagSites n) → Bool := fun _ => false
  rw [Finset.sum_eq_single ωD0]
  · have hwt : wt (pTS n t 0) (e.symm (ωS, ωD0)) = wt qS ωS := by
      unfold wt
      rw [Fintype.prod_sum_type]
      have hR : ∏ d : ↥(diagSites n), (if e.symm (ωS, ωD0) (Sum.inr d) then pTS n t 0 (Sum.inr d) else 1 - pTS n t 0 (Sum.inr d)) = 1 :=
        Finset.prod_eq_one fun d _ => by simp [e, ωD0, pTS]
      rw [hR, mul_one]
      refine Finset.prod_congr (by ext; simp) fun v _ => by
        by_cases hv : v.val ∈ interiorI n <;> simp [e, pTS, qS, hv]
    have hiff : armHybrid n (e.symm (ωS, ωD0)) ↔ armBox n (extOf (box n) ωS) := by
      have hadj : ∀ u v, adjHybrid n (e.symm (ωS, ωD0)) u v ↔ adjZ2 u v := by
        intro u v; unfold adjHybrid; simp [e, ωD0]
      have hsite : siteOf n (e.symm (ωS, ωD0)) = extOf (box n) ωS := by
        funext u; unfold siteOf extOf; split_ifs <;> rfl
      unfold armHybrid armBox
      simp only [hsite]
      constructor <;> rintro ⟨z, hz, P, h1, h2, h3, h4⟩ <;>
        exact ⟨z, hz, P, h1, h2, h3, h4.imp fun a b hab => by first | exact (hadj a b).mp hab | exact (hadj a b).mpr hab⟩
    by_cases h : armBox n (extOf (box n) ωS)
    · rw [if_pos (hiff.mpr h), if_pos h, hwt]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · intro ωD _ hne
    have hex : ∃ d : ↥(diagSites n), ωD d = true := by
      by_contra hnot; push Not at hnot
      apply hne; funext d; cases hd : ωD d
      · rfl
      · exact absurd hd (hnot d)
    rcases hex with ⟨d0, hd0⟩
    have hwt0 : wt (pTS n t 0) (e.symm (ωS, ωD)) = 0 := by
      unfold wt
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr d0)) (by simp [e, hd0, pTS])
    simp [hwt0]
  · intro hnot; exact absurd (Finset.mem_univ ωD0) hnot
private def annulusArmT (r R : ℕ) (ω : Z2 → Bool) : Prop :=
  ∃ a ∈ bdyBox r, ∃ b ∈ bdyBox R,
    ConnIn adjT ((box R).filter (fun u => (r : ℤ) ≤ lInf u)) ω true a b
private lemma annulusArmT_dependsOn (r R : ℕ) :
    DependsOnZ2 ((box R).filter (fun u => (r : ℤ) ≤ lInf u)) (annulusArmT r R) := by
  intro ω₁ ω₂ h
  unfold annulusArmT
  constructor <;> rintro ⟨a, ha, b, hb, hconn⟩
  · exact ⟨a, ha, b, hb, (connIn_dependsOn _ true a b ω₁ ω₂ h).mp hconn⟩
  · exact ⟨a, ha, b, hb, (connIn_dependsOn _ true a b ω₁ ω₂ h).mpr hconn⟩
private lemma gTS_one_le_annulusArmT {n : ℕ} (hn : 20 ≤ n) :
    gTS n (1 / 2) 1 ≤ probZ2 (box (n - 4)) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) := by
  let qS : ↥(box n) → ℝ := fun v => if v.val ∈ interiorI n then (1 / 2 : ℝ) else (3 / 4 : ℝ)
  let armT : (Z2 → Bool) → Prop := fun ω => ∃ z ∈ bdyBox n, ConnIn adjT (box n) ω true (0, 0) z
  have hg1 : gTS n (1 / 2) 1 = prob qS (fun ω => armT (extOf (box n) ω)) := by
    let e : (HybridV n → Bool) ≃ (↥(box n) → Bool) × (↥(diagSites n) → Bool) :=
      { toFun := fun ω => (fun v => ω (Sum.inl v), fun d => ω (Sum.inr d))
        invFun := fun p c => Sum.elim p.1 p.2 c
        left_inv := fun ω => by funext c; cases c <;> rfl
        right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
    unfold gTS prob
    trans (∑ x : (↥(box n) → Bool) × (↥(diagSites n) → Bool),
        if armHybrid n (e.symm x) then wt (pTS n (1 / 2) 1) (e.symm x) else 0)
    · refine Finset.sum_bij (fun ω _ => e ω) (fun _ _ => by simp)
        (fun ω₁ _ ω₂ _ h => e.injective h)
        (fun x _ => ⟨e.symm x, by simp, e.apply_symm_apply x⟩)
        (fun ω _ => by rw [e.symm_apply_apply])
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr (by ext; simp) fun ωS _ => ?_
    let ωD1 : ↥(diagSites n) → Bool := fun _ => true
    rw [Finset.sum_eq_single ωD1]
    · have hwt : wt (pTS n (1 / 2) 1) (e.symm (ωS, ωD1)) = wt qS ωS := by
        unfold wt
        rw [Fintype.prod_sum_type]
        have hR : ∏ d : ↥(diagSites n), (if e.symm (ωS, ωD1) (Sum.inr d) then pTS n (1 / 2) 1 (Sum.inr d) else 1 - pTS n (1 / 2) 1 (Sum.inr d)) = 1 :=
          Finset.prod_eq_one fun d _ => by simp [e, ωD1, pTS]
        rw [hR, mul_one]
        refine Finset.prod_congr (by ext; simp) fun v _ => by
          by_cases hv : v.val ∈ interiorI n <;> simp [e, pTS, qS, hv]
      have hiff : armHybrid n (e.symm (ωS, ωD1)) ↔ armT (extOf (box n) ωS) := by
        have hsite : siteOf n (e.symm (ωS, ωD1)) = extOf (box n) ωS := by
          funext u; unfold siteOf extOf; split_ifs <;> rfl
        unfold armHybrid armT
        simp only [hsite]
        constructor
        · rintro ⟨z, hz, P, h1, h2, h3, h4⟩
          exact ⟨z, hz, P, h1, h2, h3, h4.imp fun a b hab => adjHybrid_le_adjT _ hab⟩
        · rintro ⟨z, hz, P, h1, h2, h3, h4⟩
          refine ⟨z, hz, P, h1, h2, h3, isChain_imp_of_mem h4 fun a b ha hb hab => ?_⟩
          rcases hab with hz' | hd
          · exact Or.inl hz'
          · right
            have habox := (h3 a ha).1
            have hbbox := (h3 b hb).1
            have hk : diagKey a b ∈ diagSites n := by
              rcases diagKey_spec hd with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
              · exact Finset.mem_filter.mpr ⟨ha' ▸ habox, hb' ▸ hbbox⟩
              · exact Finset.mem_filter.mpr ⟨hb' ▸ hbbox, ha' ▸ habox⟩
            exact ⟨hd, hk, by simp [e, ωD1]⟩
      by_cases h : armT (extOf (box n) ωS)
      · rw [if_pos (hiff.mpr h), if_pos h, hwt]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · intro ωD _ hne
      have hex : ∃ d : ↥(diagSites n), ωD d = false := by
        by_contra hnot; push Not at hnot
        apply hne; funext d; cases hd : ωD d
        · exact absurd hd (hnot d)
        · rfl
      rcases hex with ⟨d0, hd0⟩
      have hwt0 : wt (pTS n (1 / 2) 1) (e.symm (ωS, ωD)) = 0 := by
        unfold wt
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr d0)) (by simp [e, hd0, pTS])
      rw [hwt0]; simp
    · intro hnot; exact absurd (Finset.mem_univ ωD1) hnot
  rw [hg1]
  have himp : ∀ ω : Z2 → Bool, armT ω → annulusArmT 4 (n - 4) ω := by
    intro ω ⟨z, hz, P, hPh, hPl, hPm, hPc⟩
    have hzn : lInf z = (n : ℤ) := mem_bdyBox.mp hz
    have hstep_lInf : ∀ u v : Z2, adjT u v → lInf v ≤ lInf u + 1 := by
      intro u v huv
      have h1 : lInf (v - u) ≤ 1 := le_trans (lInf_sub_le_tDist v u)
        (le_of_eq (tDist_eq_one_of_adjT (adjT_symm huv)))
      have heq : v = u + (v - u) := by ext <;> simp
      conv_lhs => rw [heq]
      linarith [lInf_add_le u (v - u)]
    rcases path_first_hit (T := fun u => ((n - 4 : ℕ) : ℤ) ≤ lInf u) hPh hPl (by omega) hPc with
      ⟨Q, b, hQpref, hQh, hQl, hbn, hQnot, hQc⟩
    have hb_eq : lInf b = ((n - 4 : ℕ) : ℤ) := by
      have hb0 : ((0 : ℤ), (0 : ℤ)) ≠ b := fun heq => by rw [← heq, lInf_zero] at hbn; omega
      rcases list_prev_before_last hQl hQc ⟨(0, 0), List.mem_of_head? hQh, hb0⟩ with
        ⟨prev, hpm, hpne, hpadj⟩
      have hlt : ¬ ((n - 4 : ℕ) : ℤ) ≤ lInf prev := hQnot prev hpm hpne
      have hst := hstep_lInf prev b hpadj
      omega
    have hQrev_h : Q.reverse.head? = some b := by rwa [List.head?_reverse]
    have hQrev_l : Q.reverse.getLast? = some (0, 0) := by rwa [List.getLast?_reverse]
    have hQrev_c : Q.reverse.IsChain adjT :=
      List.isChain_reverse.mpr (hQc.imp fun _ _ h => adjT_symm h)
    rcases path_first_hit (T := fun u => lInf u ≤ 4) hQrev_h hQrev_l (by simp [lInf_zero]) hQrev_c with
      ⟨Rrev, a, hRpref, hRh, hRl, ha4, hRnot, hRc⟩
    have ha_eq : lInf a = 4 := by
      have hab : b ≠ a := fun heq => by rw [← heq, hb_eq] at ha4; omega
      rcases list_prev_before_last hRl hRc ⟨b, List.mem_of_head? hRh, hab⟩ with
        ⟨prev, hpm, hpne, hpadj⟩
      have hgt : ¬ lInf prev ≤ 4 := hRnot prev hpm hpne
      have hst := hstep_lInf a prev (adjT_symm hpadj)
      omega
    refine ⟨a, mem_bdyBox.mpr ha_eq, b, mem_bdyBox.mpr hb_eq, Rrev.reverse,
      by rwa [List.head?_reverse], by rwa [List.getLast?_reverse], ?_,
      List.isChain_reverse.mpr (hRc.imp fun _ _ h => adjT_symm h)⟩
    intro u hu
    have huR : u ∈ Rrev := List.mem_reverse.mp hu
    have huQ : u ∈ Q := List.mem_reverse.mp (hRpref.subset huR)
    have huP : u ∈ P := hQpref.subset huQ
    have hule : lInf u ≤ ((n - 4 : ℕ) : ℤ) := by
      by_cases hub : u = b
      · rw [hub, hb_eq]
      · have := hQnot u huQ hub; omega
    have huge : (4 : ℤ) ≤ lInf u := by
      by_cases hua : u = a
      · rw [hua, ha_eq]
      · have := hRnot u huR hua; omega
    exact ⟨Finset.mem_filter.mpr ⟨mem_box.mpr hule, huge⟩, (hPm u huP).2⟩
  have hqS01 : ∀ v : ↥(box n), 0 ≤ qS v ∧ qS v ≤ 1 := fun v => by
    dsimp only [qS]; split_ifs <;> norm_num
  have hmono : prob qS (fun ω => armT (extOf (box n) ω)) ≤
      prob qS (fun ω => annulusArmT 4 (n - 4) (extOf (box n) ω)) :=
    prob_mono hqS01 fun ω h => himp (extOf (box n) ω) h
  refine le_trans hmono ?_
  let Ann : Finset Z2 := (box (n - 4)).filter (fun u => (4 : ℤ) ≤ lInf u)
  have hAnn_sub_box : Ann ⊆ box n := Finset.Subset.trans (Finset.filter_subset _ _) (box_mono (by omega))
  have hAnn_sub_I : Ann ⊆ interiorI n := by
    intro u hu
    have h1 := Finset.mem_filter.mp hu
    have hle : lInf u ≤ ((n - 4 : ℕ) : ℤ) := mem_box.mp h1.1
    have hge : (4 : ℤ) ≤ lInf u := h1.2
    have htge : (4 : ℤ) ≤ tDist u (0, 0) := le_trans hge (lInf_le_tDist_zero u)
    exact Finset.mem_filter.mpr ⟨hAnn_sub_box hu, htge, by omega⟩
  have hAnn_sub_n4 : Ann ⊆ box (n - 4) := Finset.filter_subset _ _
  have h1 : prob qS (fun ω => annulusArmT 4 (n - 4) (extOf (box n) ω)) =
      probZ2 Ann (fun u => if u ∈ interiorI n then (1 / 2 : ℝ) else 3 / 4) (annulusArmT 4 (n - 4)) :=
    probZ2_restrict hAnn_sub_box (fun u => if u ∈ interiorI n then (1 / 2 : ℝ) else 3 / 4)
      (annulusArmT_dependsOn 4 (n - 4))
  have h2 : probZ2 Ann (fun u => if u ∈ interiorI n then (1 / 2 : ℝ) else 3 / 4) (annulusArmT 4 (n - 4)) =
      probZ2 Ann (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) := by
    unfold probZ2 prob wt
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun u _ => ?_
      have huI := hAnn_sub_I u.property
      simp [huI]
    · rfl
  have h3 : probZ2 Ann (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) =
      probZ2 (box (n - 4)) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) :=
    (probZ2_restrict hAnn_sub_n4 (fun _ => (1 / 2 : ℝ)) (annulusArmT_dependsOn 4 (n - 4))).symm
  rw [h1, h2, h3]
private lemma aizenman_grimmett_bound {n : ℕ} (hn : 20 ≤ n) :
    thetaZ2 n (1 / 2 + cAG / 2) ≤
      probZ2 (box (n - 4)) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) := by
  have hc_pos : 0 < cAG := cAG_pos
  have hc_le : cAG ≤ 1 / 2 := cAG_le_half
  have h1 : thetaZ2 n (1 / 2 + cAG / 2) ≤ gTS n (1 / 2 + cAG / 2) 0 :=
    gTS_zero_ge_thetaZ2 n ⟨by linarith, by linarith⟩
  have h2 : gTS n (1 / 2 + cAG / 2) 0 ≤ gTS n (1 / 2 + cAG / 2) (1 / 4) := by
    refine prob_mono_p
      (fun c => by cases c with | inl v => dsimp only [pTS]; split_ifs <;> constructor <;> linarith | inr _ => simp [pTS])
      (fun c => by cases c with | inl v => dsimp only [pTS]; split_ifs <;> constructor <;> linarith | inr _ => simp [pTS]; norm_num)
      (fun c => by cases c with | inl v => simp [pTS] | inr _ => dsimp only [pTS]; norm_num)
      (armHybrid_increasing n)
  let p0 : HybridV n → ℝ := fun c =>
    match c with
    | Sum.inl v => if v.val ∈ interiorI n then 1 / 2 + cAG / 2 else 3 / 4
    | Sum.inr _ => 1 / 4
  let d : HybridV n → ℝ := fun c =>
    match c with
    | Sum.inl v => if v.val ∈ interiorI n then -(cAG / 2) else 0
    | Sum.inr _ => 1 / 2
  let F : ℝ → ℝ := fun u => prob (fun c => p0 c + u * d c) (armHybrid n)
  have hF_eq : ∀ u : ℝ, F u = gTS n (1 / 2 + (cAG / 2) * (1 - u)) (1 / 4 + u / 2) := by
    intro u
    unfold F gTS prob wt
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun c _ => ?_
      have heq : p0 c + u * d c = pTS n (1 / 2 + (cAG / 2) * (1 - u)) (1 / 4 + u / 2) c := by
        cases c with
        | inl v =>
          dsimp only [p0, d, pTS]
          split_ifs <;> ring
        | inr _ => dsimp only [p0, d, pTS]; ring
      dsimp only
      rw [heq]
    · rfl
  have hF_mono : MonotoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun u _ => (hasDerivAt_prob_linear p0 d (armHybrid n) (armHybrid_increasing n) u).continuousAt.continuousWithinAt
    · exact fun u _ => (hasDerivAt_prob_linear p0 d (armHybrid n) (armHybrid_increasing n) u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      rw [(hasDerivAt_prob_linear p0 d (armHybrid n) (armHybrid_increasing n) u).deriv]
      rw [Fintype.sum_sum_type]
      let tu := 1 / 2 + (cAG / 2) * (1 - u)
      let su := 1 / 4 + u / 2
      have hpu : (fun c => p0 c + u * d c) = pTS n tu su := by
        funext c; cases c with
        | inl v => dsimp only [p0, d, pTS, tu]; split_ifs <;> ring
        | inr _ => dsimp only [p0, d, pTS, su]; ring
      rw [hpu]
      have htu : 1 / 2 ≤ tu ∧ tu ≤ 3 / 4 := by
        dsimp only [tu]; constructor <;> nlinarith [hu_mem.1, hu_mem.2]
      have hsu : 1 / 4 ≤ su ∧ su ≤ 3 / 4 := by
        dsimp only [su]; constructor <;> linarith [hu_mem.1, hu_mem.2]
      have hineq := ag_pivotal_ineq n htu hsu
      have hL : ∑ v : ↥(box n), d (Sum.inl v) * prob (pTS n tu su) (Pivotal (armHybrid n) (Sum.inl v)) =
          -(cAG / 2) * ∑ v : ↥(box n), (if v.val ∈ interiorI n then
            prob (pTS n tu su) (Pivotal (armHybrid n) (Sum.inl v)) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by dsimp only [d]; split_ifs <;> ring
      have hR : ∑ e : ↥(diagSites n), d (Sum.inr e) * prob (pTS n tu su) (Pivotal (armHybrid n) (Sum.inr e)) =
          (1 / 2 : ℝ) * ∑ e : ↥(diagSites n), prob (pTS n tu su) (Pivotal (armHybrid n) (Sum.inr e)) := by
        rw [Finset.mul_sum]
      rw [hL, hR]
      linarith
  have h3 : gTS n (1 / 2 + cAG / 2) (1 / 4) ≤ gTS n (1 / 2) (3 / 4) := by
    have h01 := hF_mono (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
    rw [hF_eq 0, hF_eq 1] at h01
    have ht0 : 1 / 2 + cAG / 2 * ((1 : ℝ) - 0) = 1 / 2 + cAG / 2 := by ring
    have hs0 : (1 / 4 : ℝ) + 0 / 2 = 1 / 4 := by ring
    have ht1 : 1 / 2 + cAG / 2 * ((1 : ℝ) - 1) = 1 / 2 := by ring
    have hs1 : (1 / 4 : ℝ) + 1 / 2 = 3 / 4 := by ring
    rwa [ht0, hs0, ht1, hs1] at h01
  have h4 : gTS n (1 / 2) (3 / 4) ≤ gTS n (1 / 2) 1 := by
    refine prob_mono_p
      (fun c => by cases c with | inl v => dsimp only [pTS]; split_ifs <;> norm_num | inr _ => dsimp only [pTS]; norm_num)
      (fun c => by cases c with | inl v => dsimp only [pTS]; split_ifs <;> norm_num | inr _ => dsimp only [pTS]; norm_num)
      (fun c => by cases c with | inl v => simp [pTS] | inr _ => dsimp only [pTS]; norm_num)
      (armHybrid_increasing n)
  exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 (gTS_one_le_annulusArmT hn))))
end
end AizenmanGrimmett
namespace TriangularRSW
open DCTSharpness hiding box
open AizenmanGrimmett
private noncomputable abbrev box := DCTSharpness.box
private structure StripSpec where
  a : ℤ
  b : ℤ
  yBot : ℤ → ℤ
  yTop : ℤ → ℤ
  hab : a ≤ b
  hyt : ∀ x, yBot x ≤ yTop x
  hstepB : ∀ x, yBot (x + 1) = yBot x ∨ yBot (x + 1) = yBot x - 1
  hstepT : ∀ x, yTop (x + 1) = yTop x ∨ yTop (x + 1) = yTop x - 1
private lemma StripSpec.yBot_anti (s : StripSpec) {x₁ x₂ : ℤ} (h : x₁ ≤ x₂) :
    s.yBot x₂ ≤ s.yBot x₁ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hx : x₂ = x₁ + (k : ℤ) := by omega
  rw [hx]; clear hx hk h x₂
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := s.hstepB (x₁ + (k : ℤ))
    have hcast : x₁ + ((k + 1 : ℕ) : ℤ) = x₁ + (k : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    rcases h1 with h1 | h1 <;> omega
private lemma StripSpec.yTop_anti (s : StripSpec) {x₁ x₂ : ℤ} (h : x₁ ≤ x₂) :
    s.yTop x₂ ≤ s.yTop x₁ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hx : x₂ = x₁ + (k : ℤ) := by omega
  rw [hx]; clear hx hk h x₂
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := s.hstepT (x₁ + (k : ℤ))
    have hcast : x₁ + ((k + 1 : ℕ) : ℤ) = x₁ + (k : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    rcases h1 with h1 | h1 <;> omega
private lemma StripSpec.step_yBot (s : StripSpec) {u v : Z2} (h : adjT u v)
    (hu : u.2 < s.yBot u.1) : v.2 ≤ s.yBot v.1 := by
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [← h1]
    have : v.2 ≤ u.2 + 1 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h <;> omega
    omega
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · have hv : u.1 = v.1 + 1 := by omega
      have hb := s.hstepB v.1; rw [← hv] at hb; rcases hb with hb | hb <;> omega
    · have hv : v.1 = u.1 + 1 := by omega
      have hb := s.hstepB u.1; rw [← hv] at hb; rcases hb with hb | hb <;> omega
  · have hv : u.1 = v.1 + 1 := by omega
    have hb := s.hstepB v.1; rw [← hv] at hb; rcases hb with hb | hb <;> omega
  · have hv : v.1 = u.1 + 1 := by omega
    have hb := s.hstepB u.1; rw [← hv] at hb; rcases hb with hb | hb <;> omega
private lemma StripSpec.step_yTop (s : StripSpec) {u v : Z2} (h : adjT u v)
    (hu : s.yTop u.1 < u.2) : s.yTop v.1 ≤ v.2 := by
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [← h1]
    have : u.2 - 1 ≤ v.2 := by rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h <;> omega
    omega
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · have hv : u.1 = v.1 + 1 := by omega
      have ht := s.hstepT v.1; rw [← hv] at ht; rcases ht with ht | ht <;> omega
    · have hv : v.1 = u.1 + 1 := by omega
      have ht := s.hstepT u.1; rw [← hv] at ht; rcases ht with ht | ht <;> omega
  · have hv : u.1 = v.1 + 1 := by omega
    have ht := s.hstepT v.1; rw [← hv] at ht; rcases ht with ht | ht <;> omega
  · have hv : v.1 = u.1 + 1 := by omega
    have ht := s.hstepT u.1; rw [← hv] at ht; rcases ht with ht | ht <;> omega
noncomputable section
private def stripSet (s : StripSpec) : Finset Z2 :=
  (Finset.Icc s.a s.b).biUnion (fun x =>
    (Finset.Icc (s.yBot x) (s.yTop x)).map
      ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩)
private lemma mem_stripSet {s : StripSpec} {u : Z2} :
    u ∈ stripSet s ↔ s.a ≤ u.1 ∧ u.1 ≤ s.b ∧ s.yBot u.1 ≤ u.2 ∧ u.2 ≤ s.yTop u.1 := by
  simp only [stripSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hx1, hx2, hy1, hy2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨u.1, ⟨h1, h2⟩, u.2, ⟨h3, h4⟩, rfl⟩
private def CrossLR (s : StripSpec) (c : Bool) (ω : Z2 → Bool) : Prop :=
  ∃ u v, u.1 = s.a ∧ v.1 = s.b ∧ ConnIn adjT (stripSet s) ω c u v
private def CrossBT (s : StripSpec) (c : Bool) (ω : Z2 → Bool) : Prop :=
  ∃ u v, u.2 = s.yBot u.1 ∧ v.2 = s.yTop v.1 ∧ ConnIn adjT (stripSet s) ω c u v
private lemma crossLR_dependsOn (s : StripSpec) (c : Bool) :
    DependsOnZ2 (stripSet s) (CrossLR s c) := by
  intro ω₁ ω₂ h
  unfold CrossLR
  constructor <;> rintro ⟨u, v, hu, hv, hconn⟩
  · exact ⟨u, v, hu, hv, (connIn_dependsOn _ c u v ω₁ ω₂ h).mp hconn⟩
  · exact ⟨u, v, hu, hv, (connIn_dependsOn _ c u v ω₁ ω₂ h).mpr hconn⟩
private lemma crossBT_dependsOn (s : StripSpec) (c : Bool) :
    DependsOnZ2 (stripSet s) (CrossBT s c) := by
  intro ω₁ ω₂ h
  unfold CrossBT
  constructor <;> rintro ⟨u, v, hu, hv, hconn⟩
  · exact ⟨u, v, hu, hv, (connIn_dependsOn _ c u v ω₁ ω₂ h).mp hconn⟩
  · exact ⟨u, v, hu, hv, (connIn_dependsOn _ c u v ω₁ ω₂ h).mpr hconn⟩
private lemma crossLR_increasing (s : StripSpec) : IncreasingZ2 (CrossLR s true) := by
  intro ω₁ ω₂ hle ⟨u, v, hu, hv, hconn⟩
  exact ⟨u, v, hu, hv, connIn_increasing _ u v ω₁ ω₂ hle hconn⟩
private lemma crossBT_increasing (s : StripSpec) : IncreasingZ2 (CrossBT s true) := by
  intro ω₁ ω₂ hle ⟨u, v, hu, hv, hconn⟩
  exact ⟨u, v, hu, hv, connIn_increasing _ u v ω₁ ω₂ hle hconn⟩
private def crossEdgeB (u v q : Z2) : Bool :=
  decide ((u.1 = q.1 ∧ v.1 = q.1 + 1 ∧ q.2 < u.2) ∨
          (v.1 = q.1 ∧ u.1 = q.1 + 1 ∧ q.2 < v.2))
private def chainXor (e : Z2 → Z2 → Bool) : List Z2 → Bool
  | [] => false
  | [_] => false
  | u :: v :: rest => xor (e u v) (chainXor e (v :: rest))
private lemma chainXor_xor (e₁ e₂ : Z2 → Z2 → Bool) (L : List Z2) :
    xor (chainXor e₁ L) (chainXor e₂ L) = chainXor (fun u v => xor (e₁ u v) (e₂ u v)) L := by
  induction L with
  | nil => simp [chainXor]
  | cons u rest ih =>
    cases rest with
    | nil => simp [chainXor]
    | cons v bs =>
      simp only [chainXor]
      rw [← ih]
      cases e₁ u v <;> cases e₂ u v <;> cases chainXor e₁ (v :: bs) <;> cases chainXor e₂ (v :: bs) <;> rfl
private lemma chainXor_telescope {R : Z2 → Z2 → Prop} {e : Z2 → Z2 → Bool} {h : Z2 → Bool}
    {L : List Z2} {u v : Z2}
    (hL : L.IsChain R) (hh : L.head? = some u) (hl : L.getLast? = some v)
    (hstep : ∀ x y, x ∈ L → y ∈ L → R x y → e x y = xor (h x) (h y)) :
    chainXor e L = xor (h u) (h v) := by
  induction L generalizing u with
  | nil => simp at hh
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      simp [chainXor]
    | cons y bs =>
      rcases List.isChain_cons_cons.mp hL with ⟨hxy, hrest⟩
      have hl' : (y :: bs).getLast? = some v := by simpa using hl
      have hexy := hstep x y List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hxy
      have hih := ih hrest rfl hl' fun a b ha hb hab =>
        hstep a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab
      simp only [chainXor, hexy, hih]
      cases h x <;> cases h y <;> cases h v <;> rfl
private lemma adjT_cases {u v : Z2} (h : adjT u v) :
    (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1)) ∨
    (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1)) ∨
    (u.1 = v.1 + 1 ∧ v.2 = u.2 + 1) ∨
    (v.1 = u.1 + 1 ∧ u.2 = v.2 + 1) := by
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · left; refine ⟨h1, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h <;> [left; right] <;> omega
  · right; left; refine ⟨h1, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h <;> [left; right] <;> omega
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩
private lemma crossEdgeB_step_up {u v q : Z2} (_h : adjT u v)
    (huq : u ≠ (q.1, q.2 + 1)) (hvq : v ≠ (q.1, q.2 + 1)) :
    crossEdgeB u v q = crossEdgeB u v (q.1, q.2 + 1) := by
  have hu' : ¬ (u.1 = q.1 ∧ u.2 = q.2 + 1) := fun ⟨h1, h2⟩ => huq (Prod.ext h1 h2)
  have hv' : ¬ (v.1 = q.1 ∧ v.2 = q.2 + 1) := fun ⟨h1, h2⟩ => hvq (Prod.ext h1 h2)
  unfold crossEdgeB
  by_cases h1 : (u.1 = q.1 ∧ v.1 = q.1 + 1 ∧ q.2 < u.2) ∨ (v.1 = q.1 ∧ u.1 = q.1 + 1 ∧ q.2 < v.2)
  · rw [decide_eq_true h1, eq_comm, decide_eq_true]
    rcases h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · left; exact ⟨ha, hb, by omega⟩
    · right; exact ⟨ha, hb, by omega⟩
  · rw [decide_eq_false h1, eq_comm, decide_eq_false]
    rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact h1 (Or.inl ⟨ha, hb, by omega⟩)
    · exact h1 (Or.inr ⟨ha, hb, by omega⟩)
private lemma bool_xor_decide_eq {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h : (P ↔ ¬ Q) ↔ (R ↔ ¬ S)) : xor (decide P) (decide Q) = xor (decide R) (decide S) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;> simp_all
private lemma crossEdgeB_step_right {u v q : Z2} (h : adjT u v)
    (huq2 : u ≠ (q.1 + 1, q.2)) (hvq2 : v ≠ (q.1 + 1, q.2)) :
    xor (crossEdgeB u v q) (crossEdgeB u v (q.1 + 1, q.2)) =
      xor (decide (u.1 = q.1 + 1 ∧ q.2 < u.2)) (decide (v.1 = q.1 + 1 ∧ q.2 < v.2)) := by
  have hu' : ¬ (u.1 = q.1 + 1 ∧ u.2 = q.2) := fun ⟨h1, h2⟩ => huq2 (Prod.ext h1 h2)
  have hv' : ¬ (v.1 = q.1 + 1 ∧ v.2 = q.2) := fun ⟨h1, h2⟩ => hvq2 (Prod.ext h1 h2)
  unfold crossEdgeB
  refine bool_xor_decide_eq ?_
  rcases adjT_cases h with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
private lemma crossEdgeB_step_diag {u v q : Z2} (h : adjT u v)
    (huq : u ≠ q) (hvq : v ≠ q) (huq2 : u ≠ (q.1 + 1, q.2 - 1)) (hvq2 : v ≠ (q.1 + 1, q.2 - 1)) :
    xor (crossEdgeB u v q) (crossEdgeB u v (q.1 + 1, q.2 - 1)) =
      xor (decide (u.1 = q.1 + 1 ∧ q.2 ≤ u.2)) (decide (v.1 = q.1 + 1 ∧ q.2 ≤ v.2)) := by
  have hu1 : ¬ (u.1 = q.1 ∧ u.2 = q.2) := fun ⟨h1, h2⟩ => huq (Prod.ext h1 h2)
  have hv1 : ¬ (v.1 = q.1 ∧ v.2 = q.2) := fun ⟨h1, h2⟩ => hvq (Prod.ext h1 h2)
  have hu2 : ¬ (u.1 = q.1 + 1 ∧ u.2 = q.2 - 1) := fun ⟨h1, h2⟩ => huq2 (Prod.ext h1 h2)
  have hv2 : ¬ (v.1 = q.1 + 1 ∧ v.2 = q.2 - 1) := fun ⟨h1, h2⟩ => hvq2 (Prod.ext h1 h2)
  unfold crossEdgeB
  refine bool_xor_decide_eq ?_
  rcases adjT_cases h with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
private lemma strip_paths_intersect (s : StripSpec) {P Q : List Z2} {uL uR uB uT : Z2}
    (hPh : P.head? = some uL) (hPl : P.getLast? = some uR)
    (hPm : ∀ x ∈ P, x ∈ stripSet s) (hPc : P.IsChain adjT)
    (huL : uL.1 = s.a) (huR : uR.1 = s.b)
    (hQh : Q.head? = some uB) (hQl : Q.getLast? = some uT)
    (hQm : ∀ x ∈ Q, x ∈ stripSet s) (hQc : Q.IsChain adjT)
    (huB : uB.2 = s.yBot uB.1) (huT : uT.2 = s.yTop uT.1) :
    ∃ w, w ∈ P ∧ w ∈ Q := by
  by_contra hdisj; push Not at hdisj
  let pStart : Z2 := (s.a - 1, uL.2)
  let pEnd : Z2 := (s.b + 1, uR.2)
  let Pext : List Z2 := pStart :: (P ++ [pEnd])
  have hPext_h : Pext.head? = some pStart := rfl
  have hPext_l : Pext.getLast? = some pEnd := by
    dsimp only [Pext]
    rw [List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil _ _))]
    simp
  have hPext_c : Pext.IsChain adjT := by
    have hPne : P ≠ [] := by intro h; simp [h] at hPh
    have hc1 : (P ++ [pEnd]).IsChain adjT := by
      rw [List.isChain_append]
      refine ⟨hPc, List.isChain_singleton pEnd, fun x hx y hy => ?_⟩
      rw [hPl] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
      left; right; refine ⟨rfl, ?_⟩; dsimp only [pEnd]; rw [huR]; norm_num
    cases P with
    | nil => contradiction
    | cons p0 ps =>
      simp only [List.head?_cons, Option.some.injEq] at hPh; subst hPh
      refine List.isChain_cons_cons.mpr ⟨?_, hc1⟩
      left; right; refine ⟨rfl, ?_⟩; dsimp only [pStart]; rw [huL]; norm_num
  have hPext_in_strip : ∀ x ∈ Pext, s.a ≤ x.1 ∧ x.1 ≤ s.b → x ∈ P := by
    intro x hx ⟨hx1, hx2⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · dsimp only [pStart] at hx1; omega
    · rcases List.mem_append.mp hx' with hxP | hxe
      · exact hxP
      · simp only [List.mem_singleton] at hxe; subst hxe; dsimp only [pEnd] at hx2; omega
  have hPext_y : ∀ x ∈ Pext, s.yBot s.b ≤ x.2 ∧ x.2 ≤ s.yTop s.a := by
    intro x hx
    have hmem_bound : ∀ y ∈ P, s.yBot s.b ≤ y.2 ∧ y.2 ≤ s.yTop s.a := fun y hy => by
      have hm := mem_stripSet.mp (hPm y hy)
      exact ⟨le_trans (s.yBot_anti hm.2.1) hm.2.2.1, le_trans hm.2.2.2 (s.yTop_anti hm.1)⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hmem_bound uL (List.mem_of_head? hPh)
    · rcases List.mem_append.mp hx' with hxP | hxe
      · exact hmem_bound x hxP
      · simp only [List.mem_singleton] at hxe; subst hxe
        exact hmem_bound uR (List.mem_of_getLast? hPl)
  have hpar_step : ∀ q₁ q₂ : Z2, adjT q₁ q₂ →
      s.a ≤ q₁.1 ∧ q₁.1 ≤ s.b → s.a ≤ q₂.1 ∧ q₂.1 ≤ s.b →
      q₁ ∉ Pext → q₂ ∉ Pext →
      chainXor (fun u v => crossEdgeB u v q₁) Pext = chainXor (fun u v => crossEdgeB u v q₂) Pext := by
    suffices hdir : ∀ q₁ q₂ : Z2,
        ((q₂ = (q₁.1, q₁.2 + 1)) ∨ (q₂ = (q₁.1 + 1, q₁.2)) ∨ (q₂ = (q₁.1 + 1, q₁.2 - 1))) →
        s.a ≤ q₁.1 ∧ q₁.1 ≤ s.b → s.a ≤ q₂.1 ∧ q₂.1 ≤ s.b →
        q₁ ∉ Pext → q₂ ∉ Pext →
        chainXor (fun u v => crossEdgeB u v q₁) Pext = chainXor (fun u v => crossEdgeB u v q₂) Pext by
      intro q₁ q₂ hadj hq1 hq2 h1 h2
      rcases hadj with (⟨hx, hy⟩ | ⟨hy, hx⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy with h | h
        · exact (hdir q₂ q₁ (Or.inl (Prod.ext hx (by omega))) hq2 hq1 h2 h1).symm
        · exact hdir q₁ q₂ (Or.inl (Prod.ext hx.symm (by omega))) hq1 hq2 h1 h2
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx with h | h
        · exact (hdir q₂ q₁ (Or.inr (Or.inl (Prod.ext (by omega) hy))) hq2 hq1 h2 h1).symm
        · exact hdir q₁ q₂ (Or.inr (Or.inl (Prod.ext (by omega) hy.symm))) hq1 hq2 h1 h2
      · exact (hdir q₂ q₁ (Or.inr (Or.inr (Prod.ext (by omega) (by omega)))) hq2 hq1 h2 h1).symm
      · exact hdir q₁ q₂ (Or.inr (Or.inr (Prod.ext (by omega) (by omega)))) hq1 hq2 h1 h2
    intro q₁ q₂ hdir hq1 hq2 h1 h2
    suffices hxor : xor (chainXor (fun u v => crossEdgeB u v q₁) Pext)
                        (chainXor (fun u v => crossEdgeB u v q₂) Pext) = false by
      cases ha : chainXor (fun u v => crossEdgeB u v q₁) Pext <;>
      cases hb : chainXor (fun u v => crossEdgeB u v q₂) Pext <;> simp_all
    rw [chainXor_xor]
    rcases hdir with rfl | rfl | rfl
    · rw [chainXor_telescope (h := fun _ => false) hPext_c hPext_h hPext_l]
      · rfl
      · intro x y hx hy hxy
        have hne1 : x ≠ (q₁.1, q₁.2 + 1) := fun heq => h2 (heq ▸ hx)
        have hne2 : y ≠ (q₁.1, q₁.2 + 1) := fun heq => h2 (heq ▸ hy)
        rw [crossEdgeB_step_up hxy hne1 hne2]; simp
    · rw [chainXor_telescope (h := fun w => decide (w.1 = q₁.1 + 1 ∧ q₁.2 < w.2)) hPext_c hPext_h hPext_l]
      · have hs1 : pStart.1 ≠ q₁.1 + 1 := by dsimp only [pStart]; omega
        have hs2 : pEnd.1 ≠ q₁.1 + 1 := by dsimp only [pEnd]; dsimp only at hq2; omega
        simp [hs1, hs2]
      · intro x y hx hy hxy
        exact crossEdgeB_step_right hxy (fun heq => h2 (heq ▸ hx)) (fun heq => h2 (heq ▸ hy))
    · rw [chainXor_telescope (h := fun w => decide (w.1 = q₁.1 + 1 ∧ q₁.2 ≤ w.2)) hPext_c hPext_h hPext_l]
      · have hs1 : pStart.1 ≠ q₁.1 + 1 := by dsimp only [pStart]; omega
        have hs2 : pEnd.1 ≠ q₁.1 + 1 := by dsimp only [pEnd]; dsimp only at hq2; omega
        simp [hs1, hs2]
      · intro x y hx hy hxy
        exact crossEdgeB_step_diag hxy (fun heq => h1 (heq ▸ hx)) (fun heq => h1 (heq ▸ hy))
          (fun heq => h2 (heq ▸ hx)) (fun heq => h2 (heq ▸ hy))
  have hpar_Q : chainXor (fun u v => crossEdgeB u v uB) Pext =
      chainXor (fun u v => crossEdgeB u v uT) Pext := by
    have hQavoid : ∀ q ∈ Q, q ∉ Pext := fun q hq hqP =>
      hdisj q (hPext_in_strip q hqP ⟨(mem_stripSet.mp (hQm q hq)).1, (mem_stripSet.mp (hQm q hq)).2.1⟩) hq
    clear hdisj huB
    induction Q generalizing uB with
    | nil => simp at hQh
    | cons q0 qs ih =>
      simp only [List.head?_cons, Option.some.injEq] at hQh; subst hQh
      cases qs with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hQl; subst hQl; rfl
      | cons q1 qs' =>
        rcases List.isChain_cons_cons.mp hQc with ⟨h01, hrest⟩
        have hql' : (q1 :: qs').getLast? = some uT := by simpa using hQl
        have hm0 := mem_stripSet.mp (hQm q0 List.mem_cons_self)
        have hm1 := mem_stripSet.mp (hQm q1 (List.mem_cons_of_mem _ List.mem_cons_self))
        have hstep := hpar_step q0 q1 h01 ⟨hm0.1, hm0.2.1⟩ ⟨hm1.1, hm1.2.1⟩
          (hQavoid q0 List.mem_cons_self) (hQavoid q1 (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hstep]
        exact ih rfl hql' (fun x hx => hQm x (List.mem_cons_of_mem _ hx)) hrest
          (fun x hx => hQavoid x (List.mem_cons_of_mem _ hx))
  have hpar_uT : chainXor (fun u v => crossEdgeB u v uT) Pext = false := by
    have hmT := mem_stripSet.mp (hQm uT (List.mem_of_getLast? hQl))
    have hle : uT.2 ≤ s.yTop s.a + 1 := by have := s.yTop_anti hmT.1; omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have hwalk : ∀ j : ℕ, j ≤ k →
        chainXor (fun u v => crossEdgeB u v uT) Pext =
        chainXor (fun u v => crossEdgeB u v (uT.1, uT.2 + (j : ℤ))) Pext := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ih (by omega)]
        have hstep_adj : adjT (uT.1, uT.2 + (j : ℤ)) (uT.1, uT.2 + ((j + 1 : ℕ) : ℤ)) := by
          left; left; refine ⟨rfl, ?_⟩; push_cast; norm_num
        have hnot1 : (uT.1, uT.2 + (j : ℤ)) ∉ Pext := by
          intro hmem
          have hP := hPext_in_strip _ hmem ⟨hmT.1, hmT.2.1⟩
          cases j with
          | zero =>
            simp only [Nat.cast_zero, add_zero] at hP
            exact hdisj uT hP (List.mem_of_getLast? hQl)
          | succ j' =>
            have := (mem_stripSet.mp (hPm _ hP)).2.2.2
            dsimp only at this; omega
        have hnot2 : (uT.1, uT.2 + ((j + 1 : ℕ) : ℤ)) ∉ Pext := by
          intro hmem
          have hP := hPext_in_strip _ hmem ⟨hmT.1, hmT.2.1⟩
          have := (mem_stripSet.mp (hPm _ hP)).2.2.2
          dsimp only at this; omega
        exact hpar_step _ _ hstep_adj ⟨hmT.1, hmT.2.1⟩ ⟨hmT.1, hmT.2.1⟩ hnot1 hnot2
    rw [hwalk k le_rfl]
    have htop_eq : uT.2 + (k : ℤ) = s.yTop s.a + 1 := by omega
    rw [htop_eq]
    rw [chainXor_telescope (h := fun _ => false) hPext_c hPext_h hPext_l]
    · rfl
    · intro x y hx hy _
      have hx2 := (hPext_y x hx).2
      have hy2 := (hPext_y y hy).2
      unfold crossEdgeB; simp only [Bool.false_xor]
      rw [decide_eq_false]; rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega
  have hpar_uB : chainXor (fun u v => crossEdgeB u v uB) Pext = true := by
    have hmB := mem_stripSet.mp (hQm uB (List.mem_of_head? hQh))
    have hge : s.yBot s.b - 1 ≤ uB.2 := by have := s.yBot_anti hmB.2.1; omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hge)
    have hwalk : ∀ j : ℕ, j ≤ k →
        chainXor (fun u v => crossEdgeB u v uB) Pext =
        chainXor (fun u v => crossEdgeB u v (uB.1, uB.2 - (j : ℤ))) Pext := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ih (by omega)]
        have hstep_adj : adjT (uB.1, uB.2 - (j : ℤ)) (uB.1, uB.2 - ((j + 1 : ℕ) : ℤ)) := by
          left; left; refine ⟨rfl, ?_⟩; push_cast; norm_num
        have hnot1 : (uB.1, uB.2 - (j : ℤ)) ∉ Pext := by
          intro hmem
          have hP := hPext_in_strip _ hmem ⟨hmB.1, hmB.2.1⟩
          cases j with
          | zero =>
            simp only [Nat.cast_zero, sub_zero] at hP
            exact hdisj uB hP (List.mem_of_head? hQh)
          | succ j' =>
            have := (mem_stripSet.mp (hPm _ hP)).2.2.1
            dsimp only at this; omega
        have hnot2 : (uB.1, uB.2 - ((j + 1 : ℕ) : ℤ)) ∉ Pext := by
          intro hmem
          have hP := hPext_in_strip _ hmem ⟨hmB.1, hmB.2.1⟩
          have := (mem_stripSet.mp (hPm _ hP)).2.2.1
          dsimp only at this; omega
        exact hpar_step _ _ hstep_adj ⟨hmB.1, hmB.2.1⟩ ⟨hmB.1, hmB.2.1⟩ hnot1 hnot2
    rw [hwalk k le_rfl]
    have hbot_eq : uB.2 - (k : ℤ) = s.yBot s.b - 1 := by omega
    rw [hbot_eq]
    rw [chainXor_telescope (h := fun w => decide (w.1 ≤ uB.1)) hPext_c hPext_h hPext_l]
    · have hs1 : pStart.1 ≤ uB.1 := by dsimp only [pStart]; omega
      have hs2 : ¬ pEnd.1 ≤ uB.1 := by dsimp only [pEnd]; omega
      simp [hs1, hs2]
    · intro x y hx hy hxy
      have hx2 := (hPext_y x hx).1
      have hy2 := (hPext_y y hy).1
      have hdx : -1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ 1 := by
        rcases adjT_cases hxy with ⟨h1, _⟩ | ⟨_, h1 | h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      unfold crossEdgeB
      by_cases h1 : x.1 ≤ uB.1 <;> by_cases h2 : y.1 ≤ uB.1 <;> simp [h1, h2]
      · exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩
      · left; exact ⟨by omega, by omega, by omega⟩
      · right; exact ⟨by omega, by omega, by omega⟩
      · exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩
  rw [hpar_uB, hpar_uT] at hpar_Q
  cases hpar_Q
private lemma strip_cross_disjoint (s : StripSpec) (ω : Z2 → Bool) :
    ¬ (CrossLR s true ω ∧ CrossBT s false ω) := by
  rintro ⟨⟨uL, uR, huL, huR, P, hPh, hPl, hPm, hPc⟩, ⟨uB, uT, huB, huT, Q, hQh, hQl, hQm, hQc⟩⟩
  rcases strip_paths_intersect s hPh hPl (fun x hx => (hPm x hx).1) hPc huL huR
    hQh hQl (fun x hx => (hQm x hx).1) hQc huB huT with ⟨w, hwP, hwQ⟩
  have h1 := (hPm w hwP).2
  have h2 := (hQm w hwQ).2
  rw [h1] at h2; cases h2
private lemma handshaking_even_sum_deg {α : Type*} [DecidableEq α] (V : Finset α)
    (E : α → α → Prop) [DecidableRel E]
    (hSym : ∀ u v, E u v → E v u) (hIrr : ∀ u, ¬ E u u) :
    Even (∑ u ∈ V, (V.filter (E u)).card) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : ∑ u ∈ insert a s, ((insert a s).filter (E u)).card =
        (s.filter (E a)).card +
        ∑ u ∈ s, ((s.filter (E u)).card + if E u a then 1 else 0) := by
      rw [Finset.sum_insert ha]
      congr 1
      · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hvs, h⟩
          · exact absurd h (hIrr _)
          · exact ⟨hvs, h⟩
        · rintro ⟨hvs, h⟩; exact ⟨Or.inr hvs, h⟩
      · refine Finset.sum_congr rfl fun u hu => ?_
        by_cases hua : E u a
        · rw [if_pos hua]
          have heq : (insert a s).filter (E u) = insert a (s.filter (E u)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvs, h⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hvs, h⟩
            · rintro (rfl | ⟨hvs, h⟩)
              · exact ⟨Or.inl rfl, hua⟩
              · exact ⟨Or.inr hvs, h⟩
          rw [heq, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        · rw [if_neg hua]
          have heq : (insert a s).filter (E u) = s.filter (E u) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvs, h⟩
              · exact absurd h hua
              · exact ⟨hvs, h⟩
            · rintro ⟨hvs, h⟩; exact ⟨Or.inr hvs, h⟩
          rw [heq, add_zero]
    rw [hsplit, Finset.sum_add_distrib]
    have hsym_cnt : ∑ u ∈ s, (if E u a then 1 else 0) = (s.filter (E a)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext u; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, h⟩ => ⟨hu, hSym u a h⟩, fun ⟨hu, h⟩ => ⟨hu, hSym a u h⟩⟩
    rw [hsym_cnt]
    rcases ih with ⟨m, hm⟩
    refine ⟨m + (s.filter (E a)).card, ?_⟩
    omega
private abbrev Tri := Z2 × Bool
private def triNbrs (t : Tri) : List (Tri × Z2 × Z2) :=
  let x := t.1.1
  let y := t.1.2
  if t.2 then
    [(((x, y), false),     (x, y + 1),     (x + 1, y)),
     (((x, y + 1), false), (x, y + 1),     (x + 1, y + 1)),
     (((x + 1, y), false), (x + 1, y),     (x + 1, y + 1))]
  else
    [(((x, y), true),      (x, y + 1),     (x + 1, y)),
     (((x, y - 1), true),  (x, y),         (x + 1, y)),
     (((x - 1, y), true),  (x, y),         (x, y + 1))]
private def triVerts (t : Tri) : Z2 × Z2 × Z2 :=
  let x := t.1.1
  let y := t.1.2
  if t.2 then ((x, y + 1), (x + 1, y), (x + 1, y + 1))
  else ((x, y + 1), (x + 1, y), (x, y))
private lemma tri_edge_adjT {t t' : Tri} {u v : Z2} (h : (t', u, v) ∈ triNbrs t) :
    adjT u v := by
  unfold triNbrs at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · right; right; exact ⟨by omega, by omega⟩
    · left; right; exact ⟨rfl, by norm_num⟩
    · left; left; exact ⟨rfl, by norm_num⟩
  · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · right; right; exact ⟨by omega, by omega⟩
    · left; right; exact ⟨rfl, by norm_num⟩
    · left; left; exact ⟨rfl, by norm_num⟩
private lemma triNbrs_symm {t₁ t₂ : Tri} {u v : Z2} (h : (t₂, u, v) ∈ triNbrs t₁) :
    (t₁, u, v) ∈ triNbrs t₂ := by
  rcases t₁ with ⟨⟨x, y⟩, b₁⟩
  unfold triNbrs at h
  cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [triNbrs]
    · simp [triNbrs]
    · simp [triNbrs]
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [triNbrs]
    · simp [triNbrs]
    · simp [triNbrs]
private lemma triNbrs_nodup_fst (t : Tri) : ((triNbrs t).map Prod.fst).Nodup := by
  rcases t with ⟨⟨x, y⟩, b⟩
  cases b <;>
  · simp only [triNbrs, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or]
    refine ⟨⟨?_, ?_⟩, ?_, by simp⟩ <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega
private lemma odd_tri_deg (in2 in3 c1 c2 c3 : Bool) :
    Odd (([c1 != c2, in2 && (c2 != c3), in3 && (c3 != c1)].filter id).length) ↔
    ((!in2 && (c2 != c3)) != (!in3 && (c3 != c1))) = true := by
  cases in2 <;> cases in3 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide
private lemma decide_and_ne (P : Prop) [Decidable P] (a b : Bool) :
    decide (P ∧ a ≠ b) = (decide P && (a != b)) := by
  by_cases h : P <;> cases a <;> cases b <;> simp [h]
private lemma bne_comm_bool (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> decide
private lemma adjT_diff {u v : Z2} (h : adjT u v) :
    (u.1 = v.1 ∧ u.2 - v.2 = 1) ∨ (u.1 = v.1 ∧ u.2 - v.2 = -1) ∨
    (u.2 = v.2 ∧ u.1 - v.1 = 1) ∨ (u.2 = v.2 ∧ u.1 - v.1 = -1) ∨
    (u.1 - v.1 = 1 ∧ u.2 - v.2 = -1) ∨ (u.1 - v.1 = -1 ∧ u.2 - v.2 = 1) := by
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr (Or.inl ⟨h1, h⟩)
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
private lemma adjT_of_diff {u v : Z2}
    (h : (u.1 = v.1 ∧ u.2 - v.2 = 1) ∨ (u.1 = v.1 ∧ u.2 - v.2 = -1) ∨
         (u.2 = v.2 ∧ u.1 - v.1 = 1) ∨ (u.2 = v.2 ∧ u.1 - v.1 = -1) ∨
         (u.1 - v.1 = 1 ∧ u.2 - v.2 = -1) ∨ (u.1 - v.1 = -1 ∧ u.2 - v.2 = 1)) :
    adjT u v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; left; exact ⟨h1, by rw [h2]; norm_num⟩
  · left; left; exact ⟨h1, by rw [h2]; norm_num⟩
  · left; right; exact ⟨h1, by rw [h2]; norm_num⟩
  · left; right; exact ⟨h1, by rw [h2]; norm_num⟩
  · right; left; exact ⟨h1, h2⟩
  · right; right; exact ⟨h1, h2⟩
private lemma adjT_dx {u v : Z2} (h : adjT u v) : -1 ≤ u.1 - v.1 ∧ u.1 - v.1 ≤ 1 := by
  rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
private lemma filter_length_map_pred {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length = ((L.map p).filter id).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h, ih]
private lemma tri_edge_in_verts {t t' : Tri} {u v : Z2} (h : (t', u, v) ∈ triNbrs t) :
    let vs := triVerts t
    (u = vs.1 ∨ u = vs.2.1 ∨ u = vs.2.2) ∧ (v = vs.1 ∨ v = vs.2.1 ∨ v = vs.2.2) := by
  rcases t with ⟨⟨x, y⟩, b⟩
  cases b <;> simp only [triNbrs, triVerts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢
  · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp
  · rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp
private lemma tri_verts_adjT (t : Tri) (a b : Z2)
    (ha : a = (triVerts t).1 ∨ a = (triVerts t).2.1 ∨ a = (triVerts t).2.2)
    (hb : b = (triVerts t).1 ∨ b = (triVerts t).2.1 ∨ b = (triVerts t).2.2)
    (hne : a ≠ b) : adjT a b := by
  rcases t with ⟨⟨x, y⟩, bt⟩
  cases bt <;> simp only [triVerts, Bool.false_eq_true, ↓reduceIte] at ha hb
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hne
    · right; right; exact ⟨by omega, by omega⟩
    · left; left; exact ⟨rfl, by norm_num⟩
    · right; left; exact ⟨by omega, by omega⟩
    · exact absurd rfl hne
    · left; right; exact ⟨rfl, by norm_num⟩
    · left; left; exact ⟨rfl, by norm_num⟩
    · left; right; exact ⟨rfl, by norm_num⟩
    · exact absurd rfl hne
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hne
    · right; right; exact ⟨by omega, by omega⟩
    · left; right; exact ⟨rfl, by norm_num⟩
    · right; left; exact ⟨by omega, by omega⟩
    · exact absurd rfl hne
    · left; left; exact ⟨rfl, by norm_num⟩
    · left; right; exact ⟨rfl, by norm_num⟩
    · left; left; exact ⟨rfl, by norm_num⟩
    · exact absurd rfl hne
private lemma path_first_hit_dropLast {E : Z2 → Z2 → Prop} {P : List Z2} {T : Z2 → Prop}
    {u z : Z2} (hPh : P.head? = some u) (hPl : P.getLast? = some z)
    (hzT : T z) (hPc : P.IsChain E) :
    ∃ (Q : List Z2) (w : Z2),
      Q <+: P ∧ Q.head? = some u ∧ Q.getLast? = some w ∧ T w ∧
      (∀ y ∈ Q.dropLast, ¬ T y) ∧ Q.IsChain E := by
  induction P generalizing u with
  | nil => simp at hPh
  | cons p ps ih =>
    simp only [List.head?_cons, Option.some.injEq] at hPh; subst hPh
    by_cases hpT : T p
    · exact ⟨[p], p, ⟨ps, rfl⟩, rfl, rfl, hpT, by simp, List.isChain_singleton p⟩
    · cases ps with
      | nil => simp at hPl; subst hPl; exact absurd hzT hpT
      | cons q qs =>
        have hEq : E p q := (List.isChain_cons_cons.mp hPc).1
        have hcqs : (q :: qs).IsChain E := (List.isChain_cons_cons.mp hPc).2
        have hql : (q :: qs).getLast? = some z := by simpa using hPl
        rcases ih rfl hql hcqs with ⟨Q, w, ⟨R, hQR⟩, hQh, hQl, hwT, hnotT, hQc⟩
        have hQne : Q ≠ [] := by intro h; simp [h] at hQh
        refine ⟨p :: Q, w, ⟨R, by simp [hQR]⟩, rfl, ?_, hwT, ?_, ?_⟩
        · rwa [List.getLast?_cons_of_ne_nil hQne]
        · intro y hy
          rw [List.dropLast_cons_of_ne_nil hQne] at hy
          rcases List.mem_cons.mp hy with rfl | hyQ
          · exact hpT
          · exact hnotT y hyQ
        · cases Q with
          | nil => contradiction
          | cons q1 Q' =>
            simp only [List.head?_cons, Option.some.injEq] at hQh; subst hQh
            exact List.isChain_cons_cons.mpr ⟨hEq, hQc⟩
private lemma strip_cross_exists (s : StripSpec) (ω : Z2 → Bool) :
    CrossLR s true ω ∨ CrossBT s false ω := by
  let Ymin : ℤ := s.yBot s.b
  let Ymax : ℤ := s.yTop s.a
  have hYle : Ymin ≤ Ymax := le_trans (s.yBot_anti s.hab) (s.hyt s.a)
  let ωp : Z2 → Bool := fun u =>
    if u.1 < s.a then true
    else if s.b < u.1 then true
    else if u.2 < s.yBot u.1 then false
    else if s.yTop u.1 < u.2 then false
    else ω u
  have hωp_L : ∀ u : Z2, u.1 < s.a → ωp u = true := fun u h => by simp [ωp, h]
  have hωp_R : ∀ u : Z2, s.b < u.1 → ωp u = true := fun u h => by
    have h1 : ¬ u.1 < s.a := by have := s.hab; omega
    simp [ωp, h1, h]
  have hωp_B : ∀ u : Z2, s.a ≤ u.1 → u.1 ≤ s.b → u.2 < s.yBot u.1 → ωp u = false := fun u h1 h2 h3 => by
    have ha : ¬ u.1 < s.a := by omega
    have hb : ¬ s.b < u.1 := by omega
    simp [ωp, ha, hb, h3]
  have hωp_T : ∀ u : Z2, s.a ≤ u.1 → u.1 ≤ s.b → s.yTop u.1 < u.2 → ωp u = false := fun u h1 h2 h3 => by
    have ha : ¬ u.1 < s.a := by omega
    have hb : ¬ s.b < u.1 := by omega
    have hc : ¬ u.2 < s.yBot u.1 := by have := s.hyt u.1; omega
    simp [ωp, ha, hb, hc, h3]
  have hωp_in : ∀ u ∈ stripSet s, ωp u = ω u := fun u hu => by
    rcases mem_stripSet.mp hu with ⟨h1, h2, h3, h4⟩
    have ha : ¬ u.1 < s.a := by omega
    have hb : ¬ s.b < u.1 := by omega
    have hc : ¬ u.2 < s.yBot u.1 := by omega
    have hd : ¬ s.yTop u.1 < u.2 := by omega
    simp [ωp, ha, hb, hc, hd]
  let TriBox : Finset Tri :=
    (Finset.Icc (s.a - 1) s.b ×ˢ Finset.Icc (Ymin - 1) Ymax) ×ˢ (Finset.univ : Finset Bool)
  have mem_TriBox : ∀ t : Tri, t ∈ TriBox ↔
      s.a - 1 ≤ t.1.1 ∧ t.1.1 ≤ s.b ∧ Ymin - 1 ≤ t.1.2 ∧ t.1.2 ≤ Ymax := by
    intro ⟨⟨x, y⟩, b⟩; simp [TriBox, and_assoc]
  let dualE : Tri → Tri → Prop := fun t₁ t₂ =>
    ∃ u v, (t₂, u, v) ∈ triNbrs t₁ ∧ ωp u ≠ ωp v
  have hdualE_symm : ∀ t₁ t₂, dualE t₁ t₂ → dualE t₂ t₁ := by
    intro t₁ t₂ ⟨u, v, hm, hne⟩; exact ⟨u, v, triNbrs_symm hm, hne⟩
  have hdualE_irrefl : ∀ t, ¬ dualE t t := by
    intro ⟨⟨x, y⟩, b⟩ ⟨u, v, hm, _⟩
    cases b <;> simp [triNbrs] at hm
  let tBL : Tri := ((s.a - 1, Ymin - 1), false)
  let tBR : Tri := ((s.b, Ymin - 1), false)
  let tTL : Tri := ((s.a - 1, Ymax), true)
  let tTR : Tri := ((s.b, Ymax), true)
  have hBL_in : tBL ∈ TriBox := (mem_TriBox tBL).mpr ⟨le_rfl, by dsimp only [tBL]; have := s.hab; omega, le_rfl, by dsimp only [tBL]; omega⟩
  have hdeg_parity : ∀ t ∈ TriBox,
      Odd (TriBox.filter (dualE t)).card ↔ (t = tBL ∨ t = tBR ∨ t = tTL ∨ t = tTR) := by
    intro t ht
    have hcard : (TriBox.filter (dualE t)).card =
        ((triNbrs t).filter (fun e => decide (e.1 ∈ TriBox ∧ ωp e.2.1 ≠ ωp e.2.2))).length := by
      have hnd := triNbrs_nodup_fst t
      let Lf := (triNbrs t).filter (fun e => decide (e.1 ∈ TriBox ∧ ωp e.2.1 ≠ ωp e.2.2))
      have hLf_nd : (Lf.map Prod.fst).Nodup :=
        hnd.sublist (List.Sublist.map Prod.fst (List.filter_sublist))
      have hset : TriBox.filter (dualE t) = (Lf.map Prod.fst).toFinset := by
        ext t'
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Lf, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨ht', u, v, hm, hne⟩
          exact ⟨(t', u, v), ⟨hm, ht', hne⟩, rfl⟩
        · rintro ⟨⟨t'', u, v⟩, ⟨hm, ht'', hne⟩, rfl⟩
          exact ⟨ht'', u, v, hm, hne⟩
      rw [hset, List.toFinset_card_of_nodup hLf_nd, List.length_map]
    rw [hcard]
    rcases t with ⟨⟨x, y⟩, b⟩
    rcases (mem_TriBox ⟨(x, y), b⟩).mp ht with ⟨hx1, hx2, hy1, hy2⟩
    dsimp only at hx1 hx2 hy1 hy2
    cases b
    ·
      have hn1 : ((x, y), true) ∈ TriBox := (mem_TriBox _).mpr ⟨hx1, hx2, hy1, hy2⟩
      have hleft_same : x = s.a - 1 → ωp (x, y) = ωp (x, y + 1) := fun hx => by
        rw [hωp_L (x, y) (by dsimp only; omega), hωp_L (x, y + 1) (by dsimp only; omega)]
      have hbot_diff : y = Ymin - 1 → (ωp (x, y) ≠ ωp (x + 1, y) ↔ x = s.a - 1 ∨ x = s.b) := by
        intro hy
        have hlt_yBot : ∀ z : ℤ, s.a ≤ z → z ≤ s.b → y < s.yBot z := fun z hz1 hz2 => by
          have := s.yBot_anti hz2; dsimp only [Ymin] at hy; omega
        by_cases hxa : x = s.a - 1
        · have h1 : ωp (x, y) = true := hωp_L _ (by dsimp only; omega)
          have h2 : ωp (x + 1, y) = false := hωp_B _ (by dsimp only; omega) (by dsimp only; have := s.hab; omega) (hlt_yBot (x + 1) (by omega) (by have := s.hab; omega))
          rw [h1, h2]; simp [hxa]
        · by_cases hxb : x = s.b
          · have h1 : ωp (x, y) = false := hωp_B _ (by dsimp only; have := s.hab; omega) (by dsimp only; omega) (hlt_yBot x (by have := s.hab; omega) (by omega))
            have h2 : ωp (x + 1, y) = true := hωp_R _ (by dsimp only; omega)
            rw [h1, h2]; simp [hxb]
          · have h1 : ωp (x, y) = false := hωp_B _ (by dsimp only; omega) (by dsimp only; omega) (hlt_yBot x (by omega) (by omega))
            have h2 : ωp (x + 1, y) = false := hωp_B _ (by dsimp only; omega) (by dsimp only; omega) (hlt_yBot (x + 1) (by omega) (by omega))
            rw [h1, h2]; simp [hxa, hxb]
      have hin2 : ((x, y - 1), true) ∈ TriBox ↔ y ≠ Ymin - 1 := by
        rw [mem_TriBox]; dsimp only; omega
      have hin3 : ((x - 1, y), true) ∈ TriBox ↔ x ≠ s.a - 1 := by
        rw [mem_TriBox]; dsimp only; omega
      have hne_top : ((x, y), false) ≠ tTL ∧ ((x, y), false) ≠ tTR := ⟨by simp [tTL], by simp [tTR]⟩
      rw [filter_length_map_pred]
      have hmap : ((triNbrs ((x, y), false)).map
          (fun e => decide (e.1 ∈ TriBox ∧ ωp e.2.1 ≠ ωp e.2.2))) =
          [ωp (x, y + 1) != ωp (x + 1, y),
           decide (y ≠ Ymin - 1) && (ωp (x + 1, y) != ωp (x, y)),
           decide (x ≠ s.a - 1) && (ωp (x, y) != ωp (x, y + 1))] := by
        simp only [triNbrs, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          hn1, hin2, hin3, decide_and_ne, decide_true, Bool.true_and,
          bne_comm_bool (ωp (x, y)) (ωp (x + 1, y))]
      rw [hmap, odd_tri_deg]
      have h3 : (!decide (x ≠ s.a - 1) && (ωp (x, y) != ωp (x, y + 1))) = false := by
        by_cases hx : x = s.a - 1
        · rw [hleft_same hx]; simp [hx]
        · simp [hx]
      rw [h3, Bool.bne_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_not, bne_iff_ne]
      simp only [hne_top.1, hne_top.2, or_false]
      constructor
      · rintro ⟨hy, hne⟩
        rcases (hbot_diff hy).mp hne.symm with hx | hx
        · left; simp [tBL, hx, hy]
        · right; simp [tBR, hx, hy]
      · rintro (h | h)
        · simp only [tBL, Prod.mk.injEq, and_true] at h
          exact ⟨h.2, ((hbot_diff h.2).mpr (Or.inl h.1)).symm⟩
        · simp only [tBR, Prod.mk.injEq, and_true] at h
          exact ⟨h.2, ((hbot_diff h.2).mpr (Or.inr h.1)).symm⟩
    ·
      have hn1 : ((x, y), false) ∈ TriBox := (mem_TriBox _).mpr ⟨hx1, hx2, hy1, hy2⟩
      have hright_same : x = s.b → ωp (x + 1, y) = ωp (x + 1, y + 1) := fun hx => by
        rw [hωp_R (x + 1, y) (by dsimp only; omega), hωp_R (x + 1, y + 1) (by dsimp only; omega)]
      have htop_diff : y = Ymax → (ωp (x, y + 1) ≠ ωp (x + 1, y + 1) ↔ x = s.a - 1 ∨ x = s.b) := by
        intro hy
        have hgt_yTop : ∀ z : ℤ, s.a ≤ z → z ≤ s.b → s.yTop z < y + 1 := fun z hz1 hz2 => by
          have := s.yTop_anti hz1; dsimp only [Ymax] at hy; omega
        by_cases hxa : x = s.a - 1
        · have h1 : ωp (x, y + 1) = true := hωp_L _ (by dsimp only; omega)
          have h2 : ωp (x + 1, y + 1) = false := hωp_T _ (by dsimp only; omega) (by dsimp only; have := s.hab; omega) (hgt_yTop (x + 1) (by omega) (by have := s.hab; omega))
          rw [h1, h2]; simp [hxa]
        · by_cases hxb : x = s.b
          · have h1 : ωp (x, y + 1) = false := hωp_T _ (by dsimp only; have := s.hab; omega) (by dsimp only; omega) (hgt_yTop x (by have := s.hab; omega) (by omega))
            have h2 : ωp (x + 1, y + 1) = true := hωp_R _ (by dsimp only; omega)
            rw [h1, h2]; simp [hxb]
          · have h1 : ωp (x, y + 1) = false := hωp_T _ (by dsimp only; omega) (by dsimp only; omega) (hgt_yTop x (by omega) (by omega))
            have h2 : ωp (x + 1, y + 1) = false := hωp_T _ (by dsimp only; omega) (by dsimp only; omega) (hgt_yTop (x + 1) (by omega) (by omega))
            rw [h1, h2]; simp [hxa, hxb]
      have hin2 : ((x, y + 1), false) ∈ TriBox ↔ y ≠ Ymax := by
        rw [mem_TriBox]; dsimp only; omega
      have hin3 : ((x + 1, y), false) ∈ TriBox ↔ x ≠ s.b := by
        rw [mem_TriBox]; dsimp only; omega
      have hne_bot : ((x, y), true) ≠ tBL ∧ ((x, y), true) ≠ tBR := ⟨by simp [tBL], by simp [tBR]⟩
      rw [filter_length_map_pred]
      have hmap : ((triNbrs ((x, y), true)).map
          (fun e => decide (e.1 ∈ TriBox ∧ ωp e.2.1 ≠ ωp e.2.2))) =
          [ωp (x + 1, y) != ωp (x, y + 1),
           decide (y ≠ Ymax) && (ωp (x, y + 1) != ωp (x + 1, y + 1)),
           decide (x ≠ s.b) && (ωp (x + 1, y + 1) != ωp (x + 1, y))] := by
        simp only [triNbrs, ↓reduceIte, List.map_cons, List.map_nil,
          hn1, hin2, hin3, decide_and_ne, decide_true, Bool.true_and,
          bne_comm_bool (ωp (x, y + 1)) (ωp (x + 1, y)),
          bne_comm_bool (ωp (x + 1, y)) (ωp (x + 1, y + 1))]
      rw [hmap, odd_tri_deg]
      have h3 : (!decide (x ≠ s.b) && (ωp (x + 1, y + 1) != ωp (x + 1, y))) = false := by
        by_cases hx : x = s.b
        · rw [hright_same hx]; simp [hx]
        · simp [hx]
      rw [h3, Bool.bne_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_not, bne_iff_ne]
      simp only [hne_bot.1, hne_bot.2, false_or]
      constructor
      · rintro ⟨hy, hne⟩
        rcases (htop_diff hy).mp hne with hx | hx
        · left; simp [tTL, hx, hy]
        · right; simp [tTR, hx, hy]
      · rintro (h | h)
        · simp only [tTL, Prod.mk.injEq, and_true] at h
          exact ⟨h.2, (htop_diff h.2).mpr (Or.inl h.1)⟩
        · simp only [tTR, Prod.mk.injEq, and_true] at h
          exact ⟨h.2, (htop_diff h.2).mpr (Or.inr h.1)⟩
  let Reach : Tri → Prop := fun t =>
    ∃ L : List Tri, L.head? = some tBL ∧ L.getLast? = some t ∧
      (∀ x ∈ L, x ∈ TriBox) ∧ L.IsChain dualE
  let Comp : Finset Tri := TriBox.filter Reach
  have hBL_comp : tBL ∈ Comp :=
    Finset.mem_filter.mpr ⟨hBL_in, [tBL], rfl, rfl, by simp [hBL_in], List.isChain_singleton _⟩
  have hComp_closed : ∀ t₁ ∈ Comp, ∀ t₂ ∈ TriBox, dualE t₁ t₂ → t₂ ∈ Comp := by
    intro t₁ ht₁ t₂ ht₂ he
    rcases (Finset.mem_filter.mp ht₁).2 with ⟨L, hLh, hLl, hLm, hLc⟩
    refine Finset.mem_filter.mpr ⟨ht₂, L ++ [t₂], ?_, by simp, ?_, ?_⟩
    · have hLne : L ≠ [] := by intro h; simp [h] at hLh
      rwa [List.head?_append_of_ne_nil _ hLne]
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hLm x h
      · simp at h; subst h; exact ht₂
    · rw [List.isChain_append]
      refine ⟨hLc, List.isChain_singleton t₂, fun a ha b hb => ?_⟩
      rw [hLl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
      exact he
  have hdeg_comp_eq : ∀ t ∈ Comp, (Comp.filter (dualE t)).card = (TriBox.filter (dualE t)).card := by
    intro t ht
    congr 1; ext t'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht', he⟩; exact ⟨(Finset.mem_filter.mp ht').1, he⟩
    · rintro ⟨ht', he⟩; exact ⟨hComp_closed t ht t' ht' he, he⟩
  have hex_other : ∃ tStar ∈ Comp, tStar ≠ tBL ∧ (tStar = tBR ∨ tStar = tTL ∨ tStar = tTR) := by
    by_contra hnot; push Not at hnot
    have heven := handshaking_even_sum_deg Comp dualE hdualE_symm hdualE_irrefl
    have hsum_split : ∑ u ∈ Comp, (Comp.filter (dualE u)).card =
        (Comp.filter (dualE tBL)).card + ∑ u ∈ Comp.erase tBL, (Comp.filter (dualE u)).card :=
      (Finset.add_sum_erase Comp _ hBL_comp).symm
    have hBL_odd : Odd (Comp.filter (dualE tBL)).card := by
      rw [hdeg_comp_eq tBL hBL_comp, hdeg_parity tBL hBL_in]; left; rfl
    have hrest_even : Even (∑ u ∈ Comp.erase tBL, (Comp.filter (dualE u)).card) := by
      refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ ?_
      intro u hu
      have huC : u ∈ Comp := Finset.mem_of_mem_erase hu
      have huNe : u ≠ tBL := Finset.ne_of_mem_erase hu
      have huT : u ∈ TriBox := (Finset.mem_filter.mp huC).1
      rw [hdeg_comp_eq u huC]
      rw [← Nat.not_odd_iff_even, hdeg_parity u huT]
      have ⟨h1, h2, h3⟩ := hnot u huC huNe
      rintro (rfl | rfl | rfl | rfl) <;> contradiction
    rw [hsum_split] at heven
    rcases hBL_odd with ⟨a, ha⟩
    rcases hrest_even with ⟨b, hb⟩
    rcases heven with ⟨c, hc⟩
    omega
  rcases hex_other with ⟨tStar, htStarC, _, hStar_cases⟩
  rcases (Finset.mem_filter.mp htStarC).2 with ⟨L, hLh, hLl, hLm, hLc⟩
  have hpath_both : ∀ (M : List Tri) (t0 t1 : Tri),
      M.head? = some t0 → M.getLast? = some t1 → M.IsChain dualE →
      ∀ u0 v0, (u0 = (triVerts t0).1 ∨ u0 = (triVerts t0).2.1 ∨ u0 = (triVerts t0).2.2) →
      (v0 = (triVerts t0).1 ∨ v0 = (triVerts t0).2.1 ∨ v0 = (triVerts t0).2.2) →
      ωp u0 = true → ωp v0 = false →
      ∃ u1 v1, (u1 = (triVerts t1).1 ∨ u1 = (triVerts t1).2.1 ∨ u1 = (triVerts t1).2.2) ∧
        (v1 = (triVerts t1).1 ∨ v1 = (triVerts t1).2.1 ∨ v1 = (triVerts t1).2.2) ∧
        ωp u1 = true ∧ ωp v1 = false ∧
        (∃ Pt : List Z2, Pt.head? = some u0 ∧ Pt.getLast? = some u1 ∧
          (∀ x ∈ Pt, ωp x = true) ∧ Pt.IsChain adjT) ∧
        (∃ Pf : List Z2, Pf.head? = some v0 ∧ Pf.getLast? = some v1 ∧
          (∀ x ∈ Pf, ωp x = false) ∧ Pf.IsChain adjT) := by
    intro M
    induction M with
    | nil => intro _ _ h; simp at h
    | cons a rest ih =>
      intro t0 t1 hh hl hc u0 v0 hu0 hv0 hωu0 hωv0
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        exact ⟨u0, v0, hu0, hv0, hωu0, hωv0,
          ⟨[u0], rfl, rfl, by simp [hωu0], List.isChain_singleton _⟩,
          ⟨[v0], rfl, rfl, by simp [hωv0], List.isChain_singleton _⟩⟩
      | cons b bs =>
        rcases List.isChain_cons_cons.mp hc with ⟨⟨e1, e2, hm_ab, hne_e⟩, hrest⟩
        have hl' : (b :: bs).getLast? = some t1 := by simpa using hl
        have he_in_a := tri_edge_in_verts hm_ab
        have he_in_b := tri_edge_in_verts (triNbrs_symm hm_ab)
        have hstep_uv : ∃ u' v',
            (u' = (triVerts b).1 ∨ u' = (triVerts b).2.1 ∨ u' = (triVerts b).2.2) ∧
            (v' = (triVerts b).1 ∨ v' = (triVerts b).2.1 ∨ v' = (triVerts b).2.2) ∧
            ωp u' = true ∧ ωp v' = false ∧
            (u' = u0 ∨ adjT u0 u') ∧ (v' = v0 ∨ adjT v0 v') := by
          cases h1 : ωp e1 <;> cases h2 : ωp e2
          · exact absurd (h1.trans h2.symm) hne_e
          · refine ⟨e2, e1, he_in_b.2, he_in_b.1, h2, h1, ?_, ?_⟩
            · by_cases heq : e2 = u0
              · exact Or.inl heq
              · exact Or.inr (tri_verts_adjT a u0 e2 hu0 he_in_a.2 (Ne.symm heq))
            · by_cases heq : e1 = v0
              · exact Or.inl heq
              · exact Or.inr (tri_verts_adjT a v0 e1 hv0 he_in_a.1 (Ne.symm heq))
          · refine ⟨e1, e2, he_in_b.1, he_in_b.2, h1, h2, ?_, ?_⟩
            · by_cases heq : e1 = u0
              · exact Or.inl heq
              · exact Or.inr (tri_verts_adjT a u0 e1 hu0 he_in_a.1 (Ne.symm heq))
            · by_cases heq : e2 = v0
              · exact Or.inl heq
              · exact Or.inr (tri_verts_adjT a v0 e2 hv0 he_in_a.2 (Ne.symm heq))
          · exact absurd (h1.trans h2.symm) hne_e
        rcases hstep_uv with ⟨u', v', hu'b, hv'b, hωu', hωv', hstepU, hstepV⟩
        rcases ih b t1 rfl hl' hrest u' v' hu'b hv'b hωu' hωv' with
          ⟨u1, v1, hu1, hv1, hωu1, hωv1, ⟨Pt, hPth, hPtl, hPtm, hPtc⟩, ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩⟩
        refine ⟨u1, v1, hu1, hv1, hωu1, hωv1, ?_, ?_⟩
        · rcases hstepU with rfl | hadj
          · exact ⟨Pt, hPth, hPtl, hPtm, hPtc⟩
          · have hPtne : Pt ≠ [] := by intro h; simp [h] at hPth
            refine ⟨u0 :: Pt, rfl, by rwa [List.getLast?_cons_of_ne_nil hPtne], ?_, ?_⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact hωu0
              · exact hPtm x hx'
            · cases Pt with
              | nil => contradiction
              | cons p0 ps =>
                simp only [List.head?_cons, Option.some.injEq] at hPth; subst hPth
                exact List.isChain_cons_cons.mpr ⟨hadj, hPtc⟩
        · rcases hstepV with rfl | hadj
          · exact ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩
          · have hPfne : Pf ≠ [] := by intro h; simp [h] at hPfh
            refine ⟨v0 :: Pf, rfl, by rwa [List.getLast?_cons_of_ne_nil hPfne], ?_, ?_⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact hωv0
              · exact hPfm x hx'
            · cases Pf with
              | nil => contradiction
              | cons p0 ps =>
                simp only [List.head?_cons, Option.some.injEq] at hPfh; subst hPfh
                exact List.isChain_cons_cons.mpr ⟨hadj, hPfc⟩
  let u0 : Z2 := (s.a - 1, Ymin - 1)
  let v0 : Z2 := (s.a, Ymin - 1)
  have hu0_v : u0 = (triVerts tBL).1 ∨ u0 = (triVerts tBL).2.1 ∨ u0 = (triVerts tBL).2.2 := by
    right; right; simp [triVerts, tBL, u0]
  have hv0_v : v0 = (triVerts tBL).1 ∨ v0 = (triVerts tBL).2.1 ∨ v0 = (triVerts tBL).2.2 := by
    right; left; simp [triVerts, tBL, v0]
  have hωu0 : ωp u0 = true := hωp_L u0 (by dsimp only [u0]; omega)
  have hωv0 : ωp v0 = false := hωp_B v0 le_rfl s.hab (by dsimp only [v0, Ymin]; have := s.yBot_anti s.hab; omega)
  rcases hpath_both L tBL tStar hLh hLl hLc u0 v0 hu0_v hv0_v hωu0 hωv0 with
    ⟨u1, v1, hu1, hv1, hωu1, hωv1, ⟨Pt, hPth, hPtl, hPtm, hPtc⟩, ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩⟩
  have happend_one : ∀ (P : List Z2) (a b c : Z2) (col : Bool),
      P.head? = some a → P.getLast? = some b → (∀ x ∈ P, ωp x = col) → P.IsChain adjT →
      ωp c = col → (b = c ∨ adjT b c) →
      ∃ P' : List Z2, P'.head? = some a ∧ P'.getLast? = some c ∧
        (∀ x ∈ P', ωp x = col) ∧ P'.IsChain adjT := by
    intro P a b c col hPh hPl hPm hPc hωc hbc
    rcases hbc with rfl | hadj
    · exact ⟨P, hPh, hPl, hPm, hPc⟩
    · have hPne : P ≠ [] := by intro h; simp [h] at hPh
      refine ⟨P ++ [c], by rwa [List.head?_append_of_ne_nil _ hPne], by simp, ?_, ?_⟩
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hPm x h
        · simp at h; subst h; exact hωc
      · rw [List.isChain_append]
        refine ⟨hPc, List.isChain_singleton c, fun x hx y hy => ?_⟩
        rw [hPl] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact hadj
  have hextract_LR : ∀ (P : List Z2) (a b : Z2),
      P.head? = some a → P.getLast? = some b → (∀ x ∈ P, ωp x = true) → P.IsChain adjT →
      a.1 < s.a → s.b < b.1 → CrossLR s true ω := by
    intro P pa pb hPh hPl hPm hPc hpa hpb
    rcases path_first_hit_dropLast (T := fun w => s.b < w.1) hPh hPl hpb hPc with
      ⟨Q1, wR, hQ1p, hQ1h, hQ1l, hwRb, hQ1drop, hQ1c⟩
    have hQ1rev_h : Q1.reverse.head? = some wR := by rwa [List.head?_reverse]
    have hQ1rev_l : Q1.reverse.getLast? = some pa := by rwa [List.getLast?_reverse]
    have hQ1rev_c : Q1.reverse.IsChain adjT :=
      List.isChain_reverse.mpr (hQ1c.imp fun _ _ h => adjT_symm h)
    rcases path_first_hit_dropLast (T := fun w => w.1 < s.a) hQ1rev_h hQ1rev_l hpa hQ1rev_c with
      ⟨Q2rev, wL, hQ2p, hQ2h, hQ2l, hwLa, hQ2drop, hQ2c⟩
    have hQ2rev_ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
    have hQ2rev_eq : Q2rev = Q2rev.dropLast ++ [wL] := by
      have hgl := List.dropLast_append_getLast hQ2rev_ne
      have hlast : Q2rev.getLast hQ2rev_ne = wL := by
        rw [List.getLast?_eq_some_getLast hQ2rev_ne] at hQ2l; exact Option.some.inj hQ2l
      rw [← hlast]; exact hgl.symm
    let midR := Q2rev.dropLast.reverse
    have hQ2_eq : Q2rev.reverse = wL :: midR := by
      conv_lhs => rw [hQ2rev_eq]
      simp [midR]
    have hmidR_ne : midR ≠ [] := by
      intro hnil
      have : Q2rev.dropLast = [] := by simpa [midR] using hnil
      rw [this, List.nil_append] at hQ2rev_eq
      rw [hQ2rev_eq] at hQ2h; simp at hQ2h; subst hQ2h
      have := s.hab; omega
    have hmidR_last : midR.getLast? = some wR := by
      have h1 : Q2rev.reverse.getLast? = some wR := by rwa [List.getLast?_reverse]
      rw [hQ2_eq, List.getLast?_cons_of_ne_nil hmidR_ne] at h1
      exact h1
    let mid := midR.dropLast
    have hmidR_eq : midR = mid ++ [wR] := by
      have hgl := List.dropLast_append_getLast hmidR_ne
      have hlast : midR.getLast hmidR_ne = wR := by
        rw [List.getLast?_eq_some_getLast hmidR_ne] at hmidR_last; exact Option.some.inj hmidR_last
      rw [← hlast]; exact hgl.symm
    have hQ2_c : (wL :: (mid ++ [wR])).IsChain adjT := by
      have h := List.isChain_reverse.mpr (hQ2c.imp fun _ _ h => adjT_symm h)
      rwa [hQ2_eq, hmidR_eq] at h
    have hmid_ne : mid ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hQ2_c
      have hadj := (List.isChain_cons_cons.mp hQ2_c).1
      have hdx := adjT_dx hadj
      have := s.hab; omega
    have hmid_sub_Q1drop : ∀ x ∈ mid, x ∈ Q1.dropLast := by
      intro x hx
      rcases hQ2p with ⟨Rtail, hRtail⟩
      have hQ1_eq : Q1 = Rtail.reverse ++ (wL :: mid ++ [wR]) := by
        have h := congrArg List.reverse hRtail
        simp only [List.reverse_reverse, List.reverse_append] at h
        rw [hQ2_eq, hmidR_eq] at h
        simpa [List.append_assoc] using h.symm
      have hQ1drop_eq : Q1.dropLast = Rtail.reverse ++ (wL :: mid) := by
        have h1 : Q1 = (Rtail.reverse ++ (wL :: mid)) ++ [wR] := by
          rw [hQ1_eq]; simp [List.append_assoc]
        rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simp
      rw [hQ1drop_eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hmid_sub_Q2drop : ∀ x ∈ mid, x ∈ Q2rev.dropLast := by
      intro x hx
      have hx1 : x ∈ midR := by rw [hmidR_eq]; exact List.mem_append_left _ hx
      exact List.mem_reverse.mp hx1
    have hmid_mem : ∀ x ∈ mid, x ∈ stripSet s ∧ ω x = true := by
      intro x hx
      have hnotR : ¬ s.b < x.1 := hQ1drop x (hmid_sub_Q1drop x hx)
      have hnotL : ¬ x.1 < s.a := hQ2drop x (hmid_sub_Q2drop x hx)
      have hxP : x ∈ P := hQ1p.subset (List.dropLast_subset _ (hmid_sub_Q1drop x hx))
      have hωpx : ωp x = true := hPm x hxP
      have hgeB : s.yBot x.1 ≤ x.2 := by
        by_contra hlt; push Not at hlt
        rw [hωp_B x (by omega) (by omega) hlt] at hωpx; cases hωpx
      have hleT : x.2 ≤ s.yTop x.1 := by
        by_contra hgt; push Not at hgt
        rw [hωp_T x (by omega) (by omega) hgt] at hωpx; cases hωpx
      have hxS : x ∈ stripSet s := mem_stripSet.mpr ⟨by omega, by omega, hgeB, hleT⟩
      exact ⟨hxS, by rwa [← hωp_in x hxS]⟩
    cases hmeq : mid with
    | nil => contradiction
    | cons m0 ms =>
      have hm_last_ex : ∃ m1, mid.getLast? = some m1 := ⟨mid.getLast hmid_ne, List.getLast?_eq_some_getLast hmid_ne⟩
      rcases hm_last_ex with ⟨m1, hm1l⟩
      have hm0_in : m0 ∈ mid := by rw [hmeq]; exact List.mem_cons_self
      have hm1_in : m1 ∈ mid := List.mem_of_getLast? hm1l
      have hm0_s := mem_stripSet.mp (hmid_mem m0 hm0_in).1
      have hm1_s := mem_stripSet.mp (hmid_mem m1 hm1_in).1
      have hadj_L : adjT wL m0 := by
        rw [hmeq, List.cons_append] at hQ2_c
        exact (List.isChain_cons_cons.mp hQ2_c).1
      have hadj_R : adjT m1 wR := by
        have h1 : (mid ++ [wR]).IsChain adjT := by
          have h2 := (List.isChain_cons_cons.mp (by rwa [hmeq, List.cons_append] at hQ2_c)).2
          rwa [← List.cons_append, ← hmeq] at h2
        exact (List.isChain_append.mp h1).2.2 m1 hm1l wR rfl
      have hm0_a : m0.1 = s.a := by
        have hdx := adjT_dx hadj_L; omega
      have hm1_b : m1.1 = s.b := by
        have hdx := adjT_dx hadj_R; omega
      have hmid_c : mid.IsChain adjT := by
        have h1 : (mid ++ [wR]).IsChain adjT := by
          have h2 := (List.isChain_cons_cons.mp (by rwa [hmeq, List.cons_append] at hQ2_c)).2
          rwa [← List.cons_append, ← hmeq] at h2
        exact (List.isChain_append.mp h1).1
      exact ⟨m0, m1, hm0_a, hm1_b, mid, by simp [hmeq], hm1l, hmid_mem, hmid_c⟩
  have hextract_BT : ∀ (P : List Z2) (a b : Z2),
      P.head? = some a → P.getLast? = some b → (∀ x ∈ P, ωp x = false) → P.IsChain adjT →
      a.2 < s.yBot a.1 → s.yTop b.1 < b.2 → CrossBT s false ω := by
    intro P pa pb hPh hPl hPm hPc hpa hpb
    rcases path_first_hit_dropLast (T := fun w => s.yTop w.1 < w.2) hPh hPl hpb hPc with
      ⟨Q1, wT, hQ1p, hQ1h, hQ1l, hwTt, hQ1drop, hQ1c⟩
    have hQ1rev_h : Q1.reverse.head? = some wT := by rwa [List.head?_reverse]
    have hQ1rev_l : Q1.reverse.getLast? = some pa := by rwa [List.getLast?_reverse]
    have hQ1rev_c : Q1.reverse.IsChain adjT :=
      List.isChain_reverse.mpr (hQ1c.imp fun _ _ h => adjT_symm h)
    rcases path_first_hit_dropLast (T := fun w => w.2 < s.yBot w.1) hQ1rev_h hQ1rev_l hpa hQ1rev_c with
      ⟨Q2rev, wB, hQ2p, hQ2h, hQ2l, hwBb, hQ2drop, hQ2c⟩
    have hQ2rev_ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
    have hQ2rev_eq : Q2rev = Q2rev.dropLast ++ [wB] := by
      have hgl := List.dropLast_append_getLast hQ2rev_ne
      have hlast : Q2rev.getLast hQ2rev_ne = wB := by
        rw [List.getLast?_eq_some_getLast hQ2rev_ne] at hQ2l; exact Option.some.inj hQ2l
      rw [← hlast]; exact hgl.symm
    let midR := Q2rev.dropLast.reverse
    have hQ2_eq : Q2rev.reverse = wB :: midR := by
      conv_lhs => rw [hQ2rev_eq]; simp [midR]
    have hmidR_ne : midR ≠ [] := by
      intro hnil
      have : Q2rev.dropLast = [] := by simpa [midR] using hnil
      rw [this, List.nil_append] at hQ2rev_eq
      rw [hQ2rev_eq] at hQ2h; simp at hQ2h; subst hQ2h
      have := s.hyt wB.1; omega
    have hmidR_last : midR.getLast? = some wT := by
      have h1 : Q2rev.reverse.getLast? = some wT := by rwa [List.getLast?_reverse]
      rw [hQ2_eq, List.getLast?_cons_of_ne_nil hmidR_ne] at h1; exact h1
    let mid := midR.dropLast
    have hmidR_eq : midR = mid ++ [wT] := by
      have hgl := List.dropLast_append_getLast hmidR_ne
      have hlast : midR.getLast hmidR_ne = wT := by
        rw [List.getLast?_eq_some_getLast hmidR_ne] at hmidR_last; exact Option.some.inj hmidR_last
      rw [← hlast]; exact hgl.symm
    have hQ2_c : (wB :: (mid ++ [wT])).IsChain adjT := by
      have h := List.isChain_reverse.mpr (hQ2c.imp fun _ _ h => adjT_symm h)
      rwa [hQ2_eq, hmidR_eq] at h
    have hmid_ne : mid ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hQ2_c
      have hadj := (List.isChain_cons_cons.mp hQ2_c).1
      have h1 := s.step_yBot hadj hwBb
      have h2 := s.hyt wT.1
      omega
    have hmid_sub_Q1drop : ∀ x ∈ mid, x ∈ Q1.dropLast := by
      intro x hx
      rcases hQ2p with ⟨Rtail, hRtail⟩
      have hQ1_eq : Q1 = Rtail.reverse ++ (wB :: mid ++ [wT]) := by
        have h := congrArg List.reverse hRtail
        simp only [List.reverse_reverse, List.reverse_append] at h
        rw [hQ2_eq, hmidR_eq] at h
        simpa [List.append_assoc] using h.symm
      have hQ1drop_eq : Q1.dropLast = Rtail.reverse ++ (wB :: mid) := by
        have h1 : Q1 = (Rtail.reverse ++ (wB :: mid)) ++ [wT] := by
          rw [hQ1_eq]; simp [List.append_assoc]
        rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      rw [hQ1drop_eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hmid_sub_Q2drop : ∀ x ∈ mid, x ∈ Q2rev.dropLast := by
      intro x hx
      have hx1 : x ∈ midR := by rw [hmidR_eq]; exact List.mem_append_left _ hx
      exact List.mem_reverse.mp hx1
    have hmid_mem : ∀ x ∈ mid, x ∈ stripSet s ∧ ω x = false := by
      intro x hx
      have hnotT : ¬ s.yTop x.1 < x.2 := hQ1drop x (hmid_sub_Q1drop x hx)
      have hnotB : ¬ x.2 < s.yBot x.1 := hQ2drop x (hmid_sub_Q2drop x hx)
      have hxP : x ∈ P := hQ1p.subset (List.dropLast_subset _ (hmid_sub_Q1drop x hx))
      have hωpx : ωp x = false := hPm x hxP
      have hgeA : s.a ≤ x.1 := by
        by_contra hlt; push Not at hlt
        rw [hωp_L x hlt] at hωpx; cases hωpx
      have hleB : x.1 ≤ s.b := by
        by_contra hgt; push Not at hgt
        rw [hωp_R x hgt] at hωpx; cases hωpx
      have hxS : x ∈ stripSet s := mem_stripSet.mpr ⟨hgeA, hleB, by omega, by omega⟩
      exact ⟨hxS, by rwa [← hωp_in x hxS]⟩
    cases hmeq : mid with
    | nil => contradiction
    | cons m0 ms =>
      have hm_last_ex : ∃ m1, mid.getLast? = some m1 := ⟨mid.getLast hmid_ne, List.getLast?_eq_some_getLast hmid_ne⟩
      rcases hm_last_ex with ⟨m1, hm1l⟩
      have hm0_in : m0 ∈ mid := by rw [hmeq]; exact List.mem_cons_self
      have hm1_in : m1 ∈ mid := List.mem_of_getLast? hm1l
      have hm0_s := mem_stripSet.mp (hmid_mem m0 hm0_in).1
      have hm1_s := mem_stripSet.mp (hmid_mem m1 hm1_in).1
      have hadj_B : adjT wB m0 := by
        rw [hmeq, List.cons_append] at hQ2_c
        exact (List.isChain_cons_cons.mp hQ2_c).1
      have hadj_T : adjT m1 wT := by
        have h1 : (mid ++ [wT]).IsChain adjT := by
          have h2 := (List.isChain_cons_cons.mp (by rwa [hmeq, List.cons_append] at hQ2_c)).2
          rwa [← List.cons_append, ← hmeq] at h2
        exact (List.isChain_append.mp h1).2.2 m1 hm1l wT rfl
      have hm0_bot : m0.2 = s.yBot m0.1 := by
        have h1 := s.step_yBot hadj_B hwBb; omega
      have hm1_top : m1.2 = s.yTop m1.1 := by
        have h1 := s.step_yTop (adjT_symm hadj_T) hwTt; omega
      have hmid_c : mid.IsChain adjT := by
        have h1 : (mid ++ [wT]).IsChain adjT := by
          have h2 := (List.isChain_cons_cons.mp (by rwa [hmeq, List.cons_append] at hQ2_c)).2
          rwa [← List.cons_append, ← hmeq] at h2
        exact (List.isChain_append.mp h1).1
      exact ⟨m0, m1, hm0_bot, hm1_top, mid, by simp [hmeq], hm1l, hmid_mem, hmid_c⟩
  rcases hStar_cases with rfl | rfl | rfl
  · left
    let target : Z2 := (s.b + 1, Ymin - 1)
    have ht_in : target = (triVerts tBR).1 ∨ target = (triVerts tBR).2.1 ∨ target = (triVerts tBR).2.2 := by
      right; left; simp [triVerts, tBR, target]
    have hωt : ωp target = true := hωp_R target (by dsimp only [target]; omega)
    have hstep : u1 = target ∨ adjT u1 target := by
      by_cases h : u1 = target
      · exact Or.inl h
      · exact Or.inr (tri_verts_adjT tBR u1 target hu1 ht_in h)
    rcases happend_one Pt u0 u1 target true hPth hPtl hPtm hPtc hωt hstep with
      ⟨Pt', h1, h2, h3, h4⟩
    exact hextract_LR Pt' u0 target h1 h2 h3 h4 (by dsimp only [u0]; omega) (by dsimp only [target]; omega)
  · right
    let target : Z2 := (s.a, Ymax + 1)
    have ht_in : target = (triVerts tTL).1 ∨ target = (triVerts tTL).2.1 ∨ target = (triVerts tTL).2.2 := by
      right; right; simp [triVerts, tTL, target]
    have hωt : ωp target = false := hωp_T target le_rfl s.hab (by dsimp only [target, Ymax]; omega)
    have hstep : v1 = target ∨ adjT v1 target := by
      by_cases h : v1 = target
      · exact Or.inl h
      · exact Or.inr (tri_verts_adjT tTL v1 target hv1 ht_in h)
    rcases happend_one Pf v0 v1 target false hPfh hPfl hPfm hPfc hωt hstep with
      ⟨Pf', h1, h2, h3, h4⟩
    exact hextract_BT Pf' v0 target h1 h2 h3 h4
      (by dsimp only [v0, Ymin]; have := s.yBot_anti s.hab; omega)
      (by dsimp only [target, Ymax]; omega)
  · left
    let target : Z2 := (s.b + 1, Ymax + 1)
    have ht_in : target = (triVerts tTR).1 ∨ target = (triVerts tTR).2.1 ∨ target = (triVerts tTR).2.2 := by
      right; right; simp [triVerts, tTR, target]
    have hωt : ωp target = true := hωp_R target (by dsimp only [target]; omega)
    have hstep : u1 = target ∨ adjT u1 target := by
      by_cases h : u1 = target
      · exact Or.inl h
      · exact Or.inr (tri_verts_adjT tTR u1 target hu1 ht_in h)
    rcases happend_one Pt u0 u1 target true hPth hPtl hPtm hPtc hωt hstep with
      ⟨Pt', h1, h2, h3, h4⟩
    exact hextract_LR Pt' u0 target h1 h2 h3 h4 (by dsimp only [u0]; omega) (by dsimp only [target]; omega)
private lemma prob_crossLR_add_crossBT (s : StripSpec) :
    probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossLR s true) +
    probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossBT s true) = 1 := by
  have hflip : probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossBT s true) =
      probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossBT s false) := by
    unfold probZ2
    have h1 := prob_bit_flip (fun _ : ↥(stripSet s) => (1 / 2 : ℝ))
      (fun ω => CrossBT s true (extOf (stripSet s) ω))
    have hp : (fun _ : ↥(stripSet s) => (1 : ℝ) - 1 / 2) = fun _ => (1 / 2 : ℝ) := by
      funext _; norm_num
    rw [hp] at h1
    rw [h1]
    refine prob_congr fun ω => ?_
    unfold CrossBT
    constructor <;> rintro ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩ <;>
      refine ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, h4⟩
    · have hmem := (h3 x hx).1
      have hω := (h3 x hx).2
      rw [extOf_mem _ hmem] at hω ⊢
      cases h : ω ⟨x, hmem⟩ <;> simp [h] at hω ⊢
    · have hmem := (h3 x hx).1
      have hω := (h3 x hx).2
      rw [extOf_mem _ hmem] at hω ⊢
      cases h : ω ⟨x, hmem⟩ <;> simp [h] at hω ⊢
  rw [hflip]
  have hcompl : ∀ ω : ↥(stripSet s) → Bool,
      CrossBT s false (extOf (stripSet s) ω) ↔ ¬ CrossLR s true (extOf (stripSet s) ω) := by
    intro ω
    constructor
    · intro hBT hLR; exact strip_cross_disjoint s (extOf (stripSet s) ω) ⟨hLR, hBT⟩
    · intro hnot; exact (strip_cross_exists s (extOf (stripSet s) ω)).resolve_left hnot
  unfold probZ2
  rw [prob_congr hcompl]
  exact prob_add_compl _ _
private lemma half_bounds : ∀ _ : Z2, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 :=
  fun _ => ⟨by norm_num, by norm_num⟩
private lemma probZ2_mono {W : Finset Z2} {p : Z2 → ℝ} (hp : ∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1)
    {A B : (Z2 → Bool) → Prop} (hAB : ∀ ω, A ω → B ω) :
    probZ2 W p A ≤ probZ2 W p B :=
  prob_mono (fun x => hp x.val x.property) (fun _ h => hAB _ h)
private lemma probZ2_fkg {W : Finset Z2} {p : Z2 → ℝ} (hp : ∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1)
    {A B : (Z2 → Bool) → Prop} (hA : IncreasingZ2 A) (hB : IncreasingZ2 B) :
    probZ2 W p A * probZ2 W p B ≤ probZ2 W p (fun ω => A ω ∧ B ω) := by
  refine prob_fkg (fun x => hp x.val x.property) ?_ ?_
  · intro ω₁ ω₂ hle h1
    refine hA _ _ (fun x hx => ?_) h1
    by_cases hmem : x ∈ W
    · rw [extOf_mem _ hmem] at hx ⊢; exact hle ⟨x, hmem⟩ hx
    · simp [extOf, hmem] at hx
  · intro ω₁ ω₂ hle h1
    refine hB _ _ (fun x hx => ?_) h1
    by_cases hmem : x ∈ W
    · rw [extOf_mem _ hmem] at hx ⊢; exact hle ⟨x, hmem⟩ hx
    · simp [extOf, hmem] at hx
private def DecreasingZ2 (A : (Z2 → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : Z2 → Bool, (∀ x, ω₁ x = true → ω₂ x = true) → A ω₂ → A ω₁
private lemma probZ2_fkg_decreasing {W : Finset Z2} {p : Z2 → ℝ} (hp : ∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1)
    {A B : (Z2 → Bool) → Prop} (hA : DecreasingZ2 A) (hB : DecreasingZ2 B) :
    probZ2 W p A * probZ2 W p B ≤ probZ2 W p (fun ω => A ω ∧ B ω) := by
  refine prob_fkg_decreasing (fun x => hp x.val x.property) ?_ ?_
  · intro ω₁ ω₂ hle h2
    refine hA _ _ (fun x hx => ?_) h2
    by_cases hmem : x ∈ W
    · rw [extOf_mem _ hmem] at hx ⊢; exact hle ⟨x, hmem⟩ hx
    · simp [extOf, hmem] at hx
  · intro ω₁ ω₂ hle h2
    refine hB _ _ (fun x hx => ?_) h2
    by_cases hmem : x ∈ W
    · rw [extOf_mem _ hmem] at hx ⊢; exact hle ⟨x, hmem⟩ hx
    · simp [extOf, hmem] at hx
private lemma probZ2_indep {W S T : Finset Z2} (hSW : S ⊆ W) (hTW : T ⊆ W) (hST : Disjoint S T)
    (p : Z2 → ℝ) {A B : (Z2 → Bool) → Prop} (hA : DependsOnZ2 S A) (hB : DependsOnZ2 T B) :
    probZ2 W p (fun ω => A ω ∧ B ω) = probZ2 W p A * probZ2 W p B := by
  unfold probZ2
  let S' : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∈ S)
  let T' : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∈ T)
  have hdisj' : Disjoint S' T' := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  refine prob_indep_of_support hdisj' ?_ ?_
  · intro ω₁ ω₂ heq
    refine hA _ _ fun x hx => ?_
    rw [extOf_mem _ (hSW hx), extOf_mem _ (hSW hx)]
    exact heq ⟨x, hSW hx⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro ω₁ ω₂ heq
    refine hB _ _ fun x hx => ?_
    rw [extOf_mem _ (hTW hx), extOf_mem _ (hTW hx)]
    exact heq ⟨x, hTW hx⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
private lemma probZ2_bit_flip_half {W : Finset Z2} (A : (Z2 → Bool) → Prop) (hA : DependsOnZ2 W A) :
    probZ2 W (fun _ => (1 / 2 : ℝ)) (fun ω => A (fun x => !(ω x))) =
    probZ2 W (fun _ => (1 / 2 : ℝ)) A := by
  unfold probZ2
  have h1 := prob_bit_flip (fun _ : ↥W => (1 / 2 : ℝ)) (fun ω => A (extOf W ω))
  have hp : (fun _ : ↥W => (1 : ℝ) - 1 / 2) = fun _ => (1 / 2 : ℝ) := by funext _; norm_num
  rw [hp] at h1
  rw [h1]
  refine prob_congr fun ω => hA _ _ fun x hx => ?_
  rw [extOf_mem _ hx, extOf_mem _ hx]
private lemma probZ2_cond_lower {S W : Finset Z2} (hSW : S ⊆ W) (p : Z2 → ℝ)
    (hp : ∀ x ∈ W, 0 ≤ p x ∧ p x ≤ 1)
    {A B : (Z2 → Bool) → Prop} (hA : DependsOnZ2 S A) (hB : DependsOnZ2 W B)
    (c : ℝ)
    (hcond : ∀ ω₁ : Z2 → Bool, A ω₁ →
      c ≤ probZ2 (W \ S) p (fun ω₂ => B (fun x => if x ∈ S then ω₁ x else ω₂ x))) :
    c * probZ2 S p A ≤ probZ2 W p (fun ω => A ω ∧ B ω) := by
  unfold probZ2
  let combine : (↥S → Bool) × (↥(W \ S) → Bool) → (↥W → Bool) := fun ⟨ω₁, ω₂⟩ x =>
    if h : x.val ∈ S then ω₁ ⟨x.val, h⟩
    else ω₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
  let e : (↥W → Bool) ≃ (↥S → Bool) × (↥(W \ S) → Bool) :=
    { toFun := fun ω => (fun x => ω ⟨x.val, hSW x.property⟩,
                         fun x => ω ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
      invFun := combine
      left_inv := fun ω => by funext x; by_cases h : x.val ∈ S <;> simp [combine, h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by
        ext x
        · simp [combine, x.property]
        · have hx : x.val ∉ S := (Finset.mem_sdiff.mp x.property).2
          simp [combine, hx] }
  have hwt : ∀ ω₁ ω₂,
      wt (fun x : ↥W => p x.val) (combine (ω₁, ω₂)) =
      wt (fun x : ↥S => p x.val) ω₁ * wt (fun x : ↥(W \ S) => p x.val) ω₂ := by
    intro ω₁ ω₂
    unfold wt
    let s1 : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∈ S)
    let s2 : Finset ↥W := Finset.univ.filter (fun x : ↥W => x.val ∉ S)
    have hunion : Finset.univ = s1 ∪ s2 := by ext x; simp [s1, s2, em]
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → Z2) h))
        (fun x _ => ⟨⟨x.val, hSW x.property⟩, by simp [s1, x.property], rfl⟩)
        (fun x hx => by simp [combine, (Finset.mem_filter.mp hx).2])
    · refine Finset.prod_bij (fun x hx => ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(W \ S) → Z2) h))
        (fun x _ => ⟨⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩,
          by simp [s2, (Finset.mem_sdiff.mp x.property).2], rfl⟩)
        (fun x hx => by simp [combine, (Finset.mem_filter.mp hx).2])
  have hAeq : ∀ ω₁ ω₂, A (extOf W (combine (ω₁, ω₂))) ↔ A (extOf S ω₁) := by
    intro ω₁ ω₂
    refine hA _ _ fun x hx => ?_
    rw [extOf_mem _ (hSW hx), extOf_mem _ hx]; simp [combine, hx]
  have hBeq : ∀ ω₁ ω₂, B (extOf W (combine (ω₁, ω₂))) ↔
      B (fun x => if x ∈ S then extOf S ω₁ x else extOf (W \ S) ω₂ x) := by
    intro ω₁ ω₂
    refine hB _ _ fun x hx => ?_
    rw [extOf_mem _ hx]
    by_cases hxS : x ∈ S
    · simp only [combine, dif_pos hxS, if_pos hxS, extOf_mem _ hxS]
    · have hxD : x ∈ W \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
      simp only [combine, dif_neg hxS, if_neg hxS, extOf_mem _ hxD]
  have hrhs : prob (fun x : ↥W => p x.val) (fun ω => A (extOf W ω) ∧ B (extOf W ω)) =
      ∑ ω₁ : ↥S → Bool, if A (extOf S ω₁) then
        wt (fun x : ↥S => p x.val) ω₁ *
          prob (fun x : ↥(W \ S) => p x.val)
            (fun ω₂ => B (fun x => if x ∈ S then extOf S ω₁ x else extOf (W \ S) ω₂ x))
      else 0 := by
    unfold prob
    dsimp only
    trans (∑ x : (↥S → Bool) × (↥(W \ S) → Bool),
        if A (extOf W (combine x)) ∧ B (extOf W (combine x)) then
          wt (fun y : ↥W => p y.val) (combine x) else 0)
    · refine Finset.sum_bij (fun ω _ => e ω) (fun _ _ => by simp)
        (fun ω₁ _ ω₂ _ h => e.injective h)
        (fun x _ => ⟨combine x, by simp, e.apply_symm_apply x⟩)
        (fun ω _ => by
          have : combine (e ω) = ω := e.left_inv ω
          by_cases h : A (extOf W ω) ∧ B (extOf W ω) <;> simp [this, h])
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr (by ext; simp) fun ω₁ _ => ?_
    by_cases h1 : A (extOf S ω₁)
    · rw [if_pos h1, Finset.mul_sum]
      refine Finset.sum_congr (by ext; simp) fun ω₂ _ => ?_
      by_cases h2 : B (fun x => if x ∈ S then extOf S ω₁ x else extOf (W \ S) ω₂ x)
      · rw [if_pos ⟨(hAeq ω₁ ω₂).mpr h1, (hBeq ω₁ ω₂).mpr h2⟩, if_pos h2, hwt]
      · rw [if_neg (fun h => h2 ((hBeq ω₁ ω₂).mp h.2)), if_neg h2, mul_zero]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun ω₂ _ => if_neg (fun h => h1 ((hAeq ω₁ ω₂).mp h.1))
  have hlhs : c * prob (fun x : ↥S => p x.val) (fun ω => A (extOf S ω)) =
      ∑ ω₁ : ↥S → Bool, if A (extOf S ω₁) then wt (fun x : ↥S => p x.val) ω₁ * c else 0 := by
    unfold prob
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun ω₁ _ => ?_
    by_cases h1 : A (extOf S ω₁) <;> simp [h1, mul_comm]
  rw [hrhs, hlhs]
  refine Finset.sum_le_sum fun ω₁ _ => ?_
  by_cases h1 : A (extOf S ω₁)
  · rw [if_pos h1, if_pos h1]
    have hwt0 : 0 ≤ wt (fun x : ↥S => p x.val) ω₁ :=
      wt_nonneg (fun x => hp x.val (hSW x.property)) ω₁
    exact mul_le_mul_of_nonneg_left (hcond (extOf S ω₁) h1) hwt0
  · rw [if_neg h1, if_neg h1]
private lemma crossLR_decreasing (s : StripSpec) : DecreasingZ2 (CrossLR s false) := by
  intro ω₁ ω₂ hle ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩
  refine ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, h4⟩
  cases h : ω₁ x
  · rfl
  · exact absurd (hle x h) (by simp [(h3 x hx).2])
private lemma crossBT_decreasing (s : StripSpec) : DecreasingZ2 (CrossBT s false) := by
  intro ω₁ ω₂ hle ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩
  refine ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, h4⟩
  cases h : ω₁ x
  · rfl
  · exact absurd (hle x h) (by simp [(h3 x hx).2])
private def sqStrip (m : ℕ) : StripSpec where
  a := 0
  b := (m : ℤ)
  hab := Nat.cast_nonneg m
  yBot := fun _ => 0
  yTop := fun _ => (m : ℤ)
  hyt := fun _ => Nat.cast_nonneg m
  hstepB := fun _ => Or.inl rfl
  hstepT := fun _ => Or.inl rfl
private lemma prob_sqStrip_LR (m : ℕ) :
    probZ2 (stripSet (sqStrip m)) (fun _ => (1 / 2 : ℝ)) (CrossLR (sqStrip m) true) = 1 / 2 := by
  have hswap : probZ2 (stripSet (sqStrip m)) (fun _ => (1 / 2 : ℝ)) (CrossLR (sqStrip m) true) =
      probZ2 (stripSet (sqStrip m)) (fun _ => (1 / 2 : ℝ)) (CrossBT (sqStrip m) true) := by
    let sw : Z2 → Z2 := fun u => (u.2, u.1)
    have hmem : ∀ u, u ∈ stripSet (sqStrip m) → sw u ∈ stripSet (sqStrip m) := by
      intro ⟨x, y⟩ hu
      rcases mem_stripSet.mp hu with ⟨h1, h2, h3, h4⟩
      exact mem_stripSet.mpr ⟨h3, h4, h1, h2⟩
    have hadj_sw : ∀ u v, adjT u v → adjT (sw u) (sw v) := fun u v h => by
      refine adjT_of_diff ?_
      rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    have hmap := probZ2_map sw sw (fun _ _ => rfl) (fun _ _ => rfl) hmem hmem
      (fun _ => (1 / 2 : ℝ)) (CrossBT (sqStrip m) true) (crossBT_dependsOn _ _)
    rw [← hmap]
    refine probZ2_congr fun ω => ?_
    constructor
    · rintro ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩
      refine ⟨sw u, sw v, hu, hv, P.map sw, by simp [h1], by simp [h2], ?_, ?_⟩
      · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact ⟨hmem x (h3 x hx).1, by simpa [sw] using (h3 x hx).2⟩
      · exact List.isChain_map_of_isChain sw (fun _ _ h => hadj_sw _ _ h) h4
    · rintro ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩
      refine ⟨sw u, sw v, hu, hv, P.map sw, by simp [h1], by simp [h2], ?_, ?_⟩
      · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact ⟨hmem x (h3 x hx).1, (h3 x hx).2⟩
      · exact List.isChain_map_of_isChain sw (fun _ _ h => hadj_sw _ _ h) h4
  have hsum := prob_crossLR_add_crossBT (sqStrip m)
  linarith
private lemma prob_sqStrip_BT (m : ℕ) :
    probZ2 (stripSet (sqStrip m)) (fun _ => (1 / 2 : ℝ)) (CrossBT (sqStrip m) true) = 1 / 2 := by
  have h1 := prob_sqStrip_LR m
  have h2 := prob_crossLR_add_crossBT (sqStrip m)
  linarith
private def rectStrip (a b c d : ℤ) (hab : a ≤ b) (hcd : c + 1 ≤ d) : StripSpec where
  a := a
  b := b
  hab := hab
  yBot := fun x => (c - x + 1) / 2
  yTop := fun x => (d - x) / 2
  hyt := fun x => by omega
  hstepB := fun x => by omega
  hstepT := fun x => by omega
private lemma mem_rectStrip {a b c d : ℤ} {hab : a ≤ b} {hcd : c + 1 ≤ d} {u : Z2} :
    u ∈ stripSet (rectStrip a b c d hab hcd) ↔
    a ≤ u.1 ∧ u.1 ≤ b ∧ c ≤ 2 * u.2 + u.1 ∧ 2 * u.2 + u.1 ≤ d := by
  rw [mem_stripSet]
  simp only [rectStrip]
  omega
private lemma yBot_rectStrip {a b c d : ℤ} {hab : a ≤ b} {hcd : c + 1 ≤ d} {u : Z2} :
    u.2 = (rectStrip a b c d hab hcd).yBot u.1 ↔
    c ≤ 2 * u.2 + u.1 ∧ 2 * u.2 + u.1 ≤ c + 1 := by
  simp only [rectStrip]; omega
private lemma yTop_rectStrip {a b c d : ℤ} {hab : a ≤ b} {hcd : c + 1 ≤ d} {u : Z2} :
    u.2 = (rectStrip a b c d hab hcd).yTop u.1 ↔
    d - 1 ≤ 2 * u.2 + u.1 ∧ 2 * u.2 + u.1 ≤ d := by
  simp only [rectStrip]; omega
private def P_LR (a b c d : ℤ) (hab : a ≤ b) (hcd : c + 1 ≤ d) : ℝ :=
  probZ2 (stripSet (rectStrip a b c d hab hcd)) (fun _ => (1 / 2 : ℝ))
    (CrossLR (rectStrip a b c d hab hcd) true)
private def P_BT (a b c d : ℤ) (hab : a ≤ b) (hcd : c + 1 ≤ d) : ℝ :=
  probZ2 (stripSet (rectStrip a b c d hab hcd)) (fun _ => (1 / 2 : ℝ))
    (CrossBT (rectStrip a b c d hab hcd) true)
private lemma P_LR_add_P_BT {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d) :
    P_LR a b c d hab hcd + P_BT a b c d hab hcd = 1 :=
  prob_crossLR_add_crossBT (rectStrip a b c d hab hcd)
private def shiftH (k : ℤ) (u : Z2) : Z2 := (u.1 + 2 * k, u.2 - k)
private def shiftV (j : ℤ) (u : Z2) : Z2 := (u.1, u.2 + j)
private def reflH (M : ℤ) (u : Z2) : Z2 := (2 * M - u.1, u.1 + u.2 - M)
private def reflV (K : ℤ) (u : Z2) : Z2 := (u.1, K - u.1 - u.2)
private lemma adjT_shiftH (k : ℤ) {u v : Z2} (h : adjT u v) : adjT (shiftH k u) (shiftH k v) := by
  refine adjT_of_diff ?_
  rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩
  · exact Or.inr (Or.inl ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩))))
private lemma adjT_shiftV (j : ℤ) {u v : Z2} (h : adjT u v) : adjT (shiftV j u) (shiftV j v) := by
  refine adjT_of_diff ?_
  rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩
  · exact Or.inr (Or.inl ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩))))
private lemma adjT_reflH (M : ℤ) {u v : Z2} (h : adjT u v) : adjT (reflH M u) (reflH M v) := by
  refine adjT_of_diff ?_
  rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩
  · exact Or.inr (Or.inl ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [reflH]; omega, by dsimp [reflH]; omega⟩))
private lemma adjT_reflV (K : ℤ) {u v : Z2} (h : adjT u v) : adjT (reflV K u) (reflV K v) := by
  refine adjT_of_diff ?_
  rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩)
  · exact Or.inl ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩)))
private lemma reflH_invol (M : ℤ) (u : Z2) : reflH M (reflH M u) = u := by
  rcases u with ⟨x, y⟩; simp only [reflH, Prod.mk.injEq]; omega
private lemma reflV_invol (K : ℤ) (u : Z2) : reflV K (reflV K u) = u := by
  rcases u with ⟨x, y⟩; simp only [reflV, Prod.mk.injEq, true_and]; omega
private lemma P_LR_shiftH (k : ℤ) {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d) :
    P_LR (a + 2 * k) (b + 2 * k) c d (by omega) hcd = P_LR a b c d hab hcd := by
  let R₁ := rectStrip a b c d hab hcd
  let R₂ := rectStrip (a + 2 * k) (b + 2 * k) c d (by omega) hcd
  have h12 : ∀ u ∈ stripSet R₁, shiftH k u ∈ stripSet R₂ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega,
      by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩
  have h21 : ∀ u ∈ stripSet R₂, shiftH (-k) u ∈ stripSet R₁ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by dsimp [shiftH]; omega, by dsimp [shiftH]; omega,
      by dsimp [shiftH]; omega, by dsimp [shiftH]; omega⟩
  have hinv1 : ∀ u ∈ stripSet R₂, shiftH k (shiftH (-k) u) = u := fun ⟨x, y⟩ _ => by
    simp only [shiftH, Prod.mk.injEq]; omega
  have hinv2 : ∀ u ∈ stripSet R₁, shiftH (-k) (shiftH k u) = u := fun ⟨x, y⟩ _ => by
    simp only [shiftH, Prod.mk.injEq]; omega
  have hmap := probZ2_map (shiftH k) (shiftH (-k)) hinv1 hinv2 h12 h21
    (fun _ => (1 / 2 : ℝ)) (CrossLR R₂ true) (crossLR_dependsOn R₂ true)
  unfold P_LR
  rw [← hmap]
  refine probZ2_congr fun ω => ?_
  constructor
  · rintro ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩
    refine ⟨shiftH (-k) u, shiftH (-k) v, by dsimp [R₁, R₂, rectStrip, shiftH] at hu ⊢; omega,
      by dsimp [R₁, R₂, rectStrip, shiftH] at hv ⊢; omega, P.map (shiftH (-k)),
      by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (shiftH (-k)) (fun _ _ h => adjT_shiftH (-k) h) hp4⟩
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ⟨h21 x (hp3 x hx).1, (hp3 x hx).2⟩
  · rintro ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩
    refine ⟨shiftH k u, shiftH k v, by dsimp [R₁, R₂, rectStrip, shiftH] at hu ⊢; omega,
      by dsimp [R₁, R₂, rectStrip, shiftH] at hv ⊢; omega, P.map (shiftH k),
      by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (shiftH k) (fun _ _ h => adjT_shiftH k h) hp4⟩
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx1 := (hp3 x hx).1
    exact ⟨h12 x hx1, by dsimp only; rw [hinv2 x hx1]; exact (hp3 x hx).2⟩
private lemma P_BT_shiftH (k : ℤ) {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d) :
    P_BT (a + 2 * k) (b + 2 * k) c d (by omega) hcd = P_BT a b c d hab hcd := by
  have h1 := P_LR_add_P_BT (a := a + 2 * k) (b := b + 2 * k) (c := c) (d := d) (by omega) hcd
  have h2 := P_LR_add_P_BT hab hcd
  have h3 := P_LR_shiftH k hab hcd
  linarith
private lemma P_LR_shiftV (j : ℤ) {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d) :
    P_LR a b (c + 2 * j) (d + 2 * j) hab (by omega) = P_LR a b c d hab hcd := by
  let R₁ := rectStrip a b c d hab hcd
  let R₂ := rectStrip a b (c + 2 * j) (d + 2 * j) hab (by omega)
  have h12 : ∀ u ∈ stripSet R₁, shiftV j u ∈ stripSet R₂ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega,
      by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩
  have h21 : ∀ u ∈ stripSet R₂, shiftV (-j) u ∈ stripSet R₁ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by dsimp [shiftV]; omega, by dsimp [shiftV]; omega,
      by dsimp [shiftV]; omega, by dsimp [shiftV]; omega⟩
  have hinv1 : ∀ u ∈ stripSet R₂, shiftV j (shiftV (-j) u) = u := fun ⟨x, y⟩ _ => by
    simp only [shiftV, Prod.mk.injEq, true_and]; omega
  have hinv2 : ∀ u ∈ stripSet R₁, shiftV (-j) (shiftV j u) = u := fun ⟨x, y⟩ _ => by
    simp only [shiftV, Prod.mk.injEq, true_and]; omega
  have hmap := probZ2_map (shiftV j) (shiftV (-j)) hinv1 hinv2 h12 h21
    (fun _ => (1 / 2 : ℝ)) (CrossLR R₂ true) (crossLR_dependsOn R₂ true)
  unfold P_LR
  rw [← hmap]
  refine probZ2_congr fun ω => ?_
  constructor
  · rintro ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩
    refine ⟨shiftV (-j) u, shiftV (-j) v, by dsimp [R₁, R₂, rectStrip, shiftV] at hu ⊢; omega,
      by dsimp [R₁, R₂, rectStrip, shiftV] at hv ⊢; omega, P.map (shiftV (-j)),
      by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (shiftV (-j)) (fun _ _ h => adjT_shiftV (-j) h) hp4⟩
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ⟨h21 x (hp3 x hx).1, (hp3 x hx).2⟩
  · rintro ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩
    refine ⟨shiftV j u, shiftV j v, by dsimp [R₁, R₂, rectStrip, shiftV] at hu ⊢; omega,
      by dsimp [R₁, R₂, rectStrip, shiftV] at hv ⊢; omega, P.map (shiftV j),
      by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (shiftV j) (fun _ _ h => adjT_shiftV j h) hp4⟩
    intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx1 := (hp3 x hx).1
    exact ⟨h12 x hx1, by dsimp only; rw [hinv2 x hx1]; exact (hp3 x hx).2⟩
private lemma P_BT_shiftV (j : ℤ) {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d) :
    P_BT a b (c + 2 * j) (d + 2 * j) hab (by omega) = P_BT a b c d hab hcd := by
  have h1 := P_LR_add_P_BT (a := a) (b := b) (c := c + 2 * j) (d := d + 2 * j) hab (by omega)
  have h2 := P_LR_add_P_BT hab hcd
  have h3 := P_LR_shiftV j hab hcd
  linarith
private lemma P_LR_mono_vert {a b c₁ d₁ c₂ d₂ : ℤ} (hab : a ≤ b) (h1 : c₁ + 1 ≤ d₁)
    (h2 : c₂ + 1 ≤ d₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    P_LR a b c₁ d₁ hab h1 ≤ P_LR a b c₂ d₂ hab h2 := by
  let R₁ := rectStrip a b c₁ d₁ hab h1
  let R₂ := rectStrip a b c₂ d₂ hab h2
  have hsub : stripSet R₁ ⊆ stripSet R₂ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨ha, hb, hc1, hd1⟩
    exact mem_rectStrip.mpr ⟨ha, hb, by omega, by omega⟩
  unfold P_LR
  rw [← probZ2_restrict hsub _ (crossLR_dependsOn R₁ true)]
  refine probZ2_mono (fun x _ => half_bounds x) fun ω ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩ => ?_
  exact ⟨u, v, hu, hv, P, hp1, hp2, fun x hx => ⟨hsub (hp3 x hx).1, (hp3 x hx).2⟩, hp4⟩
private lemma P_BT_mono_horiz {a₁ b₁ a₂ b₂ c d : ℤ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hcd : c + 1 ≤ d) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    P_BT a₁ b₁ c d h1 hcd ≤ P_BT a₂ b₂ c d h2 hcd := by
  let R₁ := rectStrip a₁ b₁ c d h1 hcd
  let R₂ := rectStrip a₂ b₂ c d h2 hcd
  have hsub : stripSet R₁ ⊆ stripSet R₂ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨ha1, hb1, hc1, hd1⟩
    exact mem_rectStrip.mpr ⟨by omega, by omega, hc1, hd1⟩
  unfold P_BT
  rw [← probZ2_restrict hsub _ (crossBT_dependsOn R₁ true)]
  refine probZ2_mono (fun x _ => half_bounds x) fun ω ⟨u, v, hu, hv, P, hp1, hp2, hp3, hp4⟩ => ?_
  exact ⟨u, v, hu, hv, P, hp1, hp2, fun x hx => ⟨hsub (hp3 x hx).1, (hp3 x hx).2⟩, hp4⟩
private lemma P_LR_anti_horiz {a₁ b₁ a₂ b₂ c d : ℤ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hcd : c + 1 ≤ d) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    P_LR a₂ b₂ c d h2 hcd ≤ P_LR a₁ b₁ c d h1 hcd := by
  have hsum1 := P_LR_add_P_BT h1 hcd
  have hsum2 := P_LR_add_P_BT h2 hcd
  have hbt := P_BT_mono_horiz h1 h2 hcd ha hb
  linarith
private lemma crossLR_restrict_horiz {a₁ b₁ a₂ b₂ c d : ℤ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hcd : c + 1 ≤ d) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) {col : Bool} {ω : Z2 → Bool}
    (hLR : CrossLR (rectStrip a₂ b₂ c d h2 hcd) col ω) :
    CrossLR (rectStrip a₁ b₁ c d h1 hcd) col ω := by
  rcases hLR with ⟨u, v, hu, hv, P, hPh, hPl, hPm, hPc⟩
  dsimp only [rectStrip] at hu hv
  rcases path_first_hit_dropLast (T := fun w => b₁ ≤ w.1) hPh hPl (by omega) hPc with
    ⟨Q1, wR, hQ1p, hQ1h, hQ1l, hwRb, hQ1drop, hQ1c⟩
  have hQ1rev_h : Q1.reverse.head? = some wR := by rwa [List.head?_reverse]
  have hQ1rev_l : Q1.reverse.getLast? = some u := by rwa [List.getLast?_reverse]
  have hQ1rev_c : Q1.reverse.IsChain adjT :=
    List.isChain_reverse.mpr (hQ1c.imp fun _ _ h => adjT_symm h)
  rcases path_first_hit_dropLast (T := fun w => w.1 ≤ a₁) hQ1rev_h hQ1rev_l (by omega) hQ1rev_c with
    ⟨Q2rev, wL, hQ2p, hQ2h, hQ2l, hwLa, hQ2drop, hQ2c⟩
  have hQ2_h : Q2rev.reverse.head? = some wL := by rwa [List.head?_reverse]
  have hQ2_l : Q2rev.reverse.getLast? = some wR := by rwa [List.getLast?_reverse]
  have hQ2_c : Q2rev.reverse.IsChain adjT :=
    List.isChain_reverse.mpr (hQ2c.imp fun _ _ h => adjT_symm h)
  have hQ2_sub_Q1 : ∀ x ∈ Q2rev.reverse, x ∈ Q1 := fun x hx =>
    List.mem_reverse.mp (hQ2p.subset (List.mem_reverse.mp hx))
  have hQ2_mem : ∀ x ∈ Q2rev.reverse, x ∈ stripSet (rectStrip a₁ b₁ c d h1 hcd) ∧ ω x = col := by
    intro x hx
    have hxP : x ∈ P := hQ1p.subset (hQ2_sub_Q1 x hx)
    have ⟨hxR2, hωx⟩ := hPm x hxP
    rcases mem_rectStrip.mp hxR2 with ⟨_, _, hc1, hd1⟩
    have hx_le : x.1 ≤ b₁ := by
      by_cases hxw : x = wR
      · subst x
        by_cases hQ1_len : Q1 = [wR]
        · rw [hQ1_len] at hQ1h; simp at hQ1h; subst hQ1h; omega
        · have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1h
          have hQ1_eq : Q1 = Q1.dropLast ++ [wR] := by
            have hgl := List.dropLast_append_getLast hQ1ne
            have hlast : Q1.getLast hQ1ne = wR := by
              rw [List.getLast?_eq_some_getLast hQ1ne] at hQ1l; exact Option.some.inj hQ1l
            rw [← hlast]; exact hgl.symm
          have hdne : Q1.dropLast ≠ [] := by
            intro h; rw [h, List.nil_append] at hQ1_eq; exact hQ1_len hQ1_eq
          obtain ⟨prev, hprev⟩ : ∃ prev, Q1.dropLast.getLast? = some prev :=
            ⟨Q1.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
          have hadj : adjT prev wR := by
            rw [hQ1_eq] at hQ1c
            exact (List.isChain_append.mp hQ1c).2.2 prev hprev wR rfl
          have hprev_lt : ¬ b₁ ≤ prev.1 := hQ1drop prev (List.mem_of_getLast? hprev)
          have hdx := adjT_dx hadj
          omega
      · have hxQ1 : x ∈ Q1 := hQ2_sub_Q1 x hx
        have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1h
        have hQ1_eq : Q1 = Q1.dropLast ++ [wR] := by
          have hgl := List.dropLast_append_getLast hQ1ne
          have hlast : Q1.getLast hQ1ne = wR := by
            rw [List.getLast?_eq_some_getLast hQ1ne] at hQ1l; exact Option.some.inj hQ1l
          rw [← hlast]; exact hgl.symm
        rw [hQ1_eq] at hxQ1
        rcases List.mem_append.mp hxQ1 with hxd | hxr
        · have := hQ1drop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    have hx_ge : a₁ ≤ x.1 := by
      by_cases hxw : x = wL
      · subst x
        by_cases hQ2_len : Q2rev = [wL]
        · rw [hQ2_len] at hQ2h; simp at hQ2h; subst hQ2h; omega
        · have hQ2ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
          have hQ2_eq : Q2rev = Q2rev.dropLast ++ [wL] := by
            have hgl := List.dropLast_append_getLast hQ2ne
            have hlast : Q2rev.getLast hQ2ne = wL := by
              rw [List.getLast?_eq_some_getLast hQ2ne] at hQ2l; exact Option.some.inj hQ2l
            rw [← hlast]; exact hgl.symm
          have hdne : Q2rev.dropLast ≠ [] := by
            intro h; rw [h, List.nil_append] at hQ2_eq; exact hQ2_len hQ2_eq
          obtain ⟨prev, hprev⟩ : ∃ prev, Q2rev.dropLast.getLast? = some prev :=
            ⟨Q2rev.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
          have hadj : adjT prev wL := by
            rw [hQ2_eq] at hQ2c
            exact (List.isChain_append.mp hQ2c).2.2 prev hprev wL rfl
          have hprev_gt : ¬ prev.1 ≤ a₁ := hQ2drop prev (List.mem_of_getLast? hprev)
          have hdx := adjT_dx hadj
          omega
      · have hxQ2 : x ∈ Q2rev := List.mem_reverse.mp hx
        have hQ2ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
        have hQ2_eq : Q2rev = Q2rev.dropLast ++ [wL] := by
          have hgl := List.dropLast_append_getLast hQ2ne
          have hlast : Q2rev.getLast hQ2ne = wL := by
            rw [List.getLast?_eq_some_getLast hQ2ne] at hQ2l; exact Option.some.inj hQ2l
          rw [← hlast]; exact hgl.symm
        rw [hQ2_eq] at hxQ2
        rcases List.mem_append.mp hxQ2 with hxd | hxr
        · have := hQ2drop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    exact ⟨mem_rectStrip.mpr ⟨hx_ge, hx_le, hc1, hd1⟩, hωx⟩
  have hwL_mem := mem_rectStrip.mp (hQ2_mem wL (List.mem_of_head? hQ2_h)).1
  have hwR_mem := mem_rectStrip.mp (hQ2_mem wR (List.mem_of_getLast? hQ2_l)).1
  exact ⟨wL, wR, by dsimp [rectStrip]; omega, by dsimp [rectStrip]; omega,
    Q2rev.reverse, hQ2_h, hQ2_l, hQ2_mem, hQ2_c⟩
private lemma P_LR_three_ge_half (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ P_LR 0 m 0 (3 * m) (Nat.cast_nonneg m) (by omega) := by
  let S := sqStrip m
  let R := rectStrip 0 m 0 (3 * m) (Nat.cast_nonneg m) (by omega)
  have hsub : stripSet S ⊆ stripSet R := fun u hu => by
    rcases mem_stripSet.mp hu with ⟨h1, h2, h3, h4⟩
    dsimp [S, sqStrip] at h1 h2 h3 h4
    exact mem_rectStrip.mpr ⟨h1, h2, by omega, by omega⟩
  rw [← prob_sqStrip_LR m]
  unfold P_LR
  rw [← probZ2_restrict hsub _ (crossLR_dependsOn S true)]
  refine probZ2_mono (fun x _ => half_bounds x) fun ω ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩ => ?_
  exact ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨hsub (h3 x hx).1, (h3 x hx).2⟩, h4⟩
private lemma P_BT_square_ge_half (k : ℕ) (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ≤ P_BT 0 (2 * k) 0 (2 * k) (by omega) (by omega) := by
  let m : ℕ := 2 * k
  let S := sqStrip m
  let Rmid := rectStrip 0 (m : ℤ) (m : ℤ) (2 * (m : ℤ)) (by omega) (by omega)
  have hshift : P_BT 0 (2 * k) 0 (2 * k) (by omega) (by omega) =
      P_BT 0 (m : ℤ) (m : ℤ) (2 * (m : ℤ)) (by omega) (by omega) := by
    have h := P_BT_shiftV (k : ℤ) (a := 0) (b := (2 * k : ℤ)) (c := 0) (d := (2 * k : ℤ))
      (by omega) (by omega)
    convert h.symm using 2 <;> push_cast [m] <;> ring
  rw [hshift]
  have hsub : stripSet Rmid ⊆ stripSet S := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_stripSet.mpr ⟨h1, h2, by dsimp [S, sqStrip]; omega, by dsimp [S, sqStrip]; omega⟩
  rw [← prob_sqStrip_BT m]
  unfold P_BT
  rw [← probZ2_restrict hsub _ (crossBT_dependsOn Rmid true)]
  refine probZ2_mono (fun x _ => half_bounds x) fun ω ⟨u, v, hu, hv, P, hPh, hPl, hPm, hPc⟩ => ?_
  dsimp only [S, sqStrip] at hu hv
  have hu_in := mem_stripSet.mp (hPm u (List.mem_of_head? hPh)).1
  have hv_in := mem_stripSet.mp (hPm v (List.mem_of_getLast? hPl)).1
  dsimp only [S, sqStrip] at hu_in hv_in
  rcases path_first_hit_dropLast (T := fun w => 2 * (m : ℤ) - 1 ≤ 2 * w.2 + w.1) hPh hPl (by omega) hPc with
    ⟨Q1, wT, hQ1p, hQ1h, hQ1l, hwTt, hQ1drop, hQ1c⟩
  have hQ1rev_h : Q1.reverse.head? = some wT := by rwa [List.head?_reverse]
  have hQ1rev_l : Q1.reverse.getLast? = some u := by rwa [List.getLast?_reverse]
  have hQ1rev_c : Q1.reverse.IsChain adjT :=
    List.isChain_reverse.mpr (hQ1c.imp fun _ _ h => adjT_symm h)
  rcases path_first_hit_dropLast (T := fun w => 2 * w.2 + w.1 ≤ (m : ℤ) + 1) hQ1rev_h hQ1rev_l (by omega) hQ1rev_c with
    ⟨Q2rev, wB, hQ2p, hQ2h, hQ2l, hwBb, hQ2drop, hQ2c⟩
  have hQ2_h : Q2rev.reverse.head? = some wB := by rwa [List.head?_reverse]
  have hQ2_l : Q2rev.reverse.getLast? = some wT := by rwa [List.getLast?_reverse]
  have hQ2_c : Q2rev.reverse.IsChain adjT :=
    List.isChain_reverse.mpr (hQ2c.imp fun _ _ h => adjT_symm h)
  have hQ2_sub_Q1 : ∀ x ∈ Q2rev.reverse, x ∈ Q1 := fun x hx =>
    List.mem_reverse.mp (hQ2p.subset (List.mem_reverse.mp hx))
  have hstep2y : ∀ a b : Z2, adjT a b → -2 ≤ (2 * a.2 + a.1) - (2 * b.2 + b.1) ∧
      (2 * a.2 + a.1) - (2 * b.2 + b.1) ≤ 2 := fun a b h => by
    rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hQ2_mem : ∀ x ∈ Q2rev.reverse, x ∈ stripSet Rmid ∧ ω x = true := by
    intro x hx
    have hxP : x ∈ P := hQ1p.subset (hQ2_sub_Q1 x hx)
    have ⟨hxS, hωx⟩ := hPm x hxP
    rcases mem_stripSet.mp hxS with ⟨hx1, hx2, _, _⟩
    dsimp only [S, sqStrip] at hx1 hx2
    have hx_le : 2 * x.2 + x.1 ≤ 2 * (m : ℤ) := by
      by_cases hxw : x = wT
      · subst x
        by_cases hQ1_len : Q1 = [wT]
        · rw [hQ1_len] at hQ1h; simp at hQ1h; subst hQ1h; omega
        · have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1h
          have hQ1_eq : Q1 = Q1.dropLast ++ [wT] := by
            have hgl := List.dropLast_append_getLast hQ1ne
            have hlast : Q1.getLast hQ1ne = wT := by
              rw [List.getLast?_eq_some_getLast hQ1ne] at hQ1l; exact Option.some.inj hQ1l
            rw [← hlast]; exact hgl.symm
          have hdne : Q1.dropLast ≠ [] := by
            intro h; rw [h, List.nil_append] at hQ1_eq; exact hQ1_len hQ1_eq
          obtain ⟨prev, hprev⟩ : ∃ prev, Q1.dropLast.getLast? = some prev :=
            ⟨Q1.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
          have hadj : adjT prev wT := by
            rw [hQ1_eq] at hQ1c
            exact (List.isChain_append.mp hQ1c).2.2 prev hprev wT rfl
          have hprev_lt : ¬ 2 * (m : ℤ) - 1 ≤ 2 * prev.2 + prev.1 :=
            hQ1drop prev (List.mem_of_getLast? hprev)
          have hst := hstep2y prev wT hadj
          omega
      · have hxQ1 : x ∈ Q1 := hQ2_sub_Q1 x hx
        have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1h
        have hQ1_eq : Q1 = Q1.dropLast ++ [wT] := by
          have hgl := List.dropLast_append_getLast hQ1ne
          have hlast : Q1.getLast hQ1ne = wT := by
            rw [List.getLast?_eq_some_getLast hQ1ne] at hQ1l; exact Option.some.inj hQ1l
          rw [← hlast]; exact hgl.symm
        rw [hQ1_eq] at hxQ1
        rcases List.mem_append.mp hxQ1 with hxd | hxr
        · have := hQ1drop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    have hx_ge : (m : ℤ) ≤ 2 * x.2 + x.1 := by
      by_cases hxw : x = wB
      · subst x
        by_cases hQ2_len : Q2rev = [wB]
        · rw [hQ2_len] at hQ2h; simp at hQ2h; subst hQ2h; omega
        · have hQ2ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
          have hQ2_eq : Q2rev = Q2rev.dropLast ++ [wB] := by
            have hgl := List.dropLast_append_getLast hQ2ne
            have hlast : Q2rev.getLast hQ2ne = wB := by
              rw [List.getLast?_eq_some_getLast hQ2ne] at hQ2l; exact Option.some.inj hQ2l
            rw [← hlast]; exact hgl.symm
          have hdne : Q2rev.dropLast ≠ [] := by
            intro h; rw [h, List.nil_append] at hQ2_eq; exact hQ2_len hQ2_eq
          obtain ⟨prev, hprev⟩ : ∃ prev, Q2rev.dropLast.getLast? = some prev :=
            ⟨Q2rev.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
          have hadj : adjT prev wB := by
            rw [hQ2_eq] at hQ2c
            exact (List.isChain_append.mp hQ2c).2.2 prev hprev wB rfl
          have hprev_gt : ¬ 2 * prev.2 + prev.1 ≤ (m : ℤ) + 1 :=
            hQ2drop prev (List.mem_of_getLast? hprev)
          have hst := hstep2y prev wB hadj
          omega
      · have hxQ2 : x ∈ Q2rev := List.mem_reverse.mp hx
        have hQ2ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
        have hQ2_eq : Q2rev = Q2rev.dropLast ++ [wB] := by
          have hgl := List.dropLast_append_getLast hQ2ne
          have hlast : Q2rev.getLast hQ2ne = wB := by
            rw [List.getLast?_eq_some_getLast hQ2ne] at hQ2l; exact Option.some.inj hQ2l
          rw [← hlast]; exact hgl.symm
        rw [hQ2_eq] at hxQ2
        rcases List.mem_append.mp hxQ2 with hxd | hxr
        · have := hQ2drop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    exact ⟨mem_rectStrip.mpr ⟨hx1, hx2, hx_ge, hx_le⟩, hωx⟩
  have hwB_mem := mem_rectStrip.mp (hQ2_mem wB (List.mem_of_head? hQ2_h)).1
  have hwT_mem := mem_rectStrip.mp (hQ2_mem wT (List.mem_of_getLast? hQ2_l)).1
  exact ⟨wB, wT, yBot_rectStrip.mpr ⟨hwB_mem.2.2.1, hwBb⟩, yTop_rectStrip.mpr ⟨hwTt, hwT_mem.2.2.2⟩,
    Q2rev.reverse, hQ2_h, hQ2_l, hQ2_mem, hQ2_c⟩
private lemma P_LR_thin_le_quarter {m h : ℕ} (hh : 2 ≤ h) (hmh : 2 * h + 6 ≤ m) :
    P_LR 0 m 0 h (Nat.cast_nonneg m) (by omega) ≤ 1 / 4 := by
  let k : ℕ := (h + 1) / 2
  have hk1 : 1 ≤ k := by omega
  have h2k_ge : h ≤ 2 * k := by omega
  have h2k_le : 2 * (2 * k) + 2 ≤ m := by omega
  have hstep1 : P_LR 0 m 0 h (Nat.cast_nonneg m) (by omega) ≤
      P_LR 0 m 0 (2 * k) (Nat.cast_nonneg m) (by omega) :=
    P_LR_mono_vert (Nat.cast_nonneg m) (by omega) (by omega) le_rfl (by omega)
  let Rbig := rectStrip 0 m 0 (2 * k) (Nat.cast_nonneg m) (by omega)
  let R₁ := rectStrip 0 (2 * k) 0 (2 * k) (by omega) (by omega)
  let R₂ := rectStrip (2 * k + 2) (4 * k + 2) 0 (2 * k) (by omega) (by omega)
  have hsub1 : stripSet R₁ ⊆ stripSet Rbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨h1, by omega, h3, h4⟩
  have hsub2 : stripSet R₂ ⊆ stripSet Rbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by omega, by omega, h3, h4⟩
  have hdisj : Disjoint (stripSet R₁) (stripSet R₂) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have h1 := mem_rectStrip.mp hu1
    have h2 := mem_rectStrip.mp hu2
    omega
  have himp : ∀ ω, CrossLR Rbig true ω → CrossLR R₁ true ω ∧ CrossLR R₂ true ω := fun ω hLR =>
    ⟨crossLR_restrict_horiz (by omega) (Nat.cast_nonneg m) (by omega) le_rfl (by omega) hLR,
     crossLR_restrict_horiz (by omega) (Nat.cast_nonneg m) (by omega) (by omega) (by omega) hLR⟩
  have hstep2 : P_LR 0 m 0 (2 * k) (Nat.cast_nonneg m) (by omega) ≤
      P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) *
      P_LR (2 * k + 2) (4 * k + 2) 0 (2 * k) (by omega) (by omega) := by
    unfold P_LR
    calc probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossLR Rbig true)
        ≤ probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (fun ω => CrossLR R₁ true ω ∧ CrossLR R₂ true ω) :=
          probZ2_mono (fun x _ => half_bounds x) himp
      _ = probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossLR R₁ true) *
          probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossLR R₂ true) :=
          probZ2_indep hsub1 hsub2 hdisj _ (crossLR_dependsOn R₁ true) (crossLR_dependsOn R₂ true)
      _ = _ := by
          rw [probZ2_restrict hsub1 _ (crossLR_dependsOn R₁ true),
              probZ2_restrict hsub2 _ (crossLR_dependsOn R₂ true)]
  have hR2_eq : P_LR (2 * k + 2) (4 * k + 2) 0 (2 * k) (by omega) (by omega) =
      P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) := by
    have h := P_LR_shiftH ((k : ℤ) + 1) (a := 0) (b := (2 * k : ℤ)) (c := 0) (d := (2 * k : ℤ))
      (by omega) (by omega)
    convert h using 2 <;> ring
  have hR1_le : P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) ≤ 1 / 2 := by
    have hsum := P_LR_add_P_BT (a := 0) (b := (2 * k : ℤ)) (c := 0) (d := (2 * k : ℤ))
      (by omega) (by omega)
    have hbt := P_BT_square_ge_half k hk1
    linarith
  have hR1_nn : 0 ≤ P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) :=
    prob_nonneg (fun x => half_bounds x.val) _
  rw [hR2_eq] at hstep2
  have hsq : P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) *
      P_LR 0 (2 * k) 0 (2 * k) (by omega) (by omega) ≤ 1 / 4 := by nlinarith
  linarith
private lemma rectStrip_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ} {hab₁ : a₁ ≤ b₁} {hcd₁ : c₁ + 1 ≤ d₁}
    {hab₂ : a₂ ≤ b₂} {hcd₂ : c₂ + 1 ≤ d₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    rectStrip a₁ b₁ c₁ d₁ hab₁ hcd₁ = rectStrip a₂ b₂ c₂ d₂ hab₂ hcd₂ := by
  subst ha hb hc hd; rfl
private lemma probZ2_single_site {W : Finset Z2} (p : Z2 → ℝ) {v : Z2} (hv : v ∈ W) :
    probZ2 W p (fun ω => ω v = true) = p v := by
  have hsub : ({v} : Finset Z2) ⊆ W := Finset.singleton_subset_iff.mpr hv
  have hdep : DependsOnZ2 {v} (fun ω => ω v = true) := fun ω₁ ω₂ heq => by
    dsimp only; rw [heq v (Finset.mem_singleton_self v)]
  rw [probZ2_restrict hsub p hdep]
  unfold probZ2 prob
  let e : (↥({v} : Finset Z2) → Bool) ≃ Bool :=
    { toFun := fun ω => ω ⟨v, Finset.mem_singleton_self v⟩
      invFun := fun b _ => b
      left_inv := fun ω => by
        funext ⟨x, hx⟩; simp only [Finset.mem_singleton] at hx; subst hx; rfl
      right_inv := fun _ => rfl }
  trans (∑ b : Bool, if (extOf {v} (e.symm b)) v = true then wt (fun x : ↥({v} : Finset Z2) => p x.val) (e.symm b) else 0)
  · refine Finset.sum_bij (fun ω _ => e ω) (fun _ _ => by simp)
      (fun ω₁ _ ω₂ _ h => e.injective h)
      (fun b _ => ⟨e.symm b, by simp, e.apply_symm_apply b⟩)
      (fun ω _ => by
        have hinv : e.symm (e ω) = ω := e.symm_apply_apply ω
        by_cases h : extOf {v} ω v = true <;> simp [hinv, h])
  have hwt_b : ∀ b : Bool, wt (fun x : ↥({v} : Finset Z2) => p x.val) (e.symm b) = if b then p v else 1 - p v := by
    intro b; unfold wt
    have huniv : (Finset.univ : Finset ↥({v} : Finset Z2)) = {⟨v, Finset.mem_singleton_self v⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hx
    rw [huniv, Finset.prod_singleton]; rfl
  simp only [Fintype.sum_bool, hwt_b, extOf_mem _ (Finset.mem_singleton_self v)]
  simp [e]
private lemma P_BT_step_down (m h : ℕ) (hh : 3 ≤ h) :
    (1 / 2 : ℝ) * P_BT 0 m 0 ((h - 1 : ℕ) : ℤ) (Nat.cast_nonneg m) (by omega) ≤
    P_BT 0 m 0 (h : ℤ) (Nat.cast_nonneg m) (by omega) := by
  let R1 := rectStrip 0 m 0 ((h - 1 : ℕ) : ℤ) (Nat.cast_nonneg m) (by omega)
  let R2 := rectStrip 0 m 0 (h : ℤ) (Nat.cast_nonneg m) (by omega)
  have hsub : stripSet R1 ⊆ stripSet R2 := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨h1, h2, h3, by omega⟩
  unfold P_BT
  refine le_trans (probZ2_cond_lower hsub (fun _ => (1 / 2 : ℝ)) (fun x _ => half_bounds x)
    (B := CrossBT R2 true) (crossBT_dependsOn R1 true) (crossBT_dependsOn R2 true) (1 / 2) ?_) ?_
  · intro ω₁ hBT1
    rcases hBT1 with ⟨u, v, hu, hv, P, hPh, hPl, hPm, hPc⟩
    have hv_top := yTop_rectStrip.mp hv
    have hv_in := mem_rectStrip.mp (hPm v (List.mem_of_getLast? hPl)).1
    have hP_lift : ∀ ω₂ : Z2 → Bool, ∀ x ∈ P, x ∈ stripSet R2 ∧ (if x ∈ stripSet R1 then ω₁ x else ω₂ x) = true := by
      intro ω₂ x hx
      have ⟨hx1, hωx⟩ := hPm x hx
      exact ⟨hsub hx1, by rw [if_pos hx1]; exact hωx⟩
    by_cases hv_hi : 2 * v.2 + v.1 = (h : ℤ) - 1
    · have hall : ∀ ω₂ : Z2 → Bool, CrossBT R2 true (fun x => if x ∈ stripSet R1 then ω₁ x else ω₂ x) := fun ω₂ =>
        ⟨u, v, by simpa [R1, R2, rectStrip] using hu, yTop_rectStrip.mpr ⟨by omega, by omega⟩,
          P, hPh, hPl, hP_lift ω₂, hPc⟩
      have h1 : probZ2 (stripSet R2 \ stripSet R1) (fun _ => (1 / 2 : ℝ)) (fun _ => True) = 1 := by
        unfold probZ2 prob; simp [sum_wt_eq_one]
      have hle : probZ2 (stripSet R2 \ stripSet R1) (fun _ => (1 / 2 : ℝ)) (fun _ => True) ≤
          probZ2 (stripSet R2 \ stripSet R1) (fun _ => (1 / 2 : ℝ))
            (fun ω₂ => CrossBT R2 true (fun x => if x ∈ stripSet R1 then ω₁ x else ω₂ x)) :=
        probZ2_mono (fun x _ => half_bounds x) (fun ω₂ _ => hall ω₂)
      linarith
    · let v' : Z2 := (v.1, v.2 + 1)
      have hv'_in2 : v' ∈ stripSet R2 :=
        mem_rectStrip.mpr ⟨hv_in.1, hv_in.2.1, by dsimp [v']; omega, by dsimp [v']; omega⟩
      have hv'_notin1 : v' ∉ stripSet R1 := by
        intro hm; have := mem_rectStrip.mp hm; dsimp [v'] at this; omega
      have hv'_sdiff : v' ∈ stripSet R2 \ stripSet R1 := Finset.mem_sdiff.mpr ⟨hv'_in2, hv'_notin1⟩
      have hadj_vv' : adjT v v' := by left; left; exact ⟨rfl, by dsimp [v']; norm_num⟩
      have himp : ∀ ω₂ : Z2 → Bool, ω₂ v' = true →
          CrossBT R2 true (fun x => if x ∈ stripSet R1 then ω₁ x else ω₂ x) := by
        intro ω₂ hωv'
        have hPne : P ≠ [] := by intro h; simp [h] at hPh
        refine ⟨u, v', by simpa [R1, R2, rectStrip] using hu,
          yTop_rectStrip.mpr ⟨by dsimp [v']; omega, by dsimp [v']; omega⟩,
          P ++ [v'], by rwa [List.head?_append_of_ne_nil _ hPne], by simp, ?_, ?_⟩
        · intro x hx; rcases List.mem_append.mp hx with hxP | hx'
          · exact hP_lift ω₂ x hxP
          · simp at hx'; subst x
            exact ⟨hv'_in2, by dsimp only; rw [if_neg hv'_notin1]; exact hωv'⟩
        · rw [List.isChain_append]
          refine ⟨hPc, List.isChain_singleton v', fun a ha b hb => ?_⟩
          rw [hPl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
          exact hadj_vv'
      have hsingle : probZ2 (stripSet R2 \ stripSet R1) (fun _ => (1 / 2 : ℝ))
          (fun ω₂ => ω₂ v' = true) = 1 / 2 :=
        probZ2_single_site (fun _ => (1 / 2 : ℝ)) hv'_sdiff
      exact le_trans (le_of_eq hsingle.symm) (probZ2_mono (fun x _ => half_bounds x) himp)
  · exact probZ2_mono (fun x _ => half_bounds x) (fun _ h => h.2)
private lemma exists_hScale (m : ℕ) (hm : 12 ≤ m) :
    ∃ h : ℕ, ∃ hh : 2 ≤ h, (1 / 2 : ℝ) ≤ P_LR 0 m 0 (h : ℤ) (Nat.cast_nonneg m) (by omega) :=
  ⟨3 * m, by omega, by
    have h1 := P_LR_three_ge_half m (by omega)
    convert h1 using 2; push_cast; ring⟩
private noncomputable def hScale (m : ℕ) (hm : 12 ≤ m) : ℕ :=
  Nat.find (exists_hScale m hm)
private lemma hScale_spec (m : ℕ) (hm : 12 ≤ m) :
    ∃ hh : 2 ≤ hScale m hm, (1 / 2 : ℝ) ≤ P_LR 0 m 0 (hScale m hm) (Nat.cast_nonneg m) (by omega) :=
  Nat.find_spec (exists_hScale m hm)
private lemma hScale_le_three (m : ℕ) (hm : 12 ≤ m) : hScale m hm ≤ 3 * m :=
  Nat.find_min' (exists_hScale m hm) ⟨by omega, by
    have h1 := P_LR_three_ge_half m (by omega)
    convert h1 using 2; push_cast; ring⟩
private lemma hScale_ge_quarter (m : ℕ) (hm : 12 ≤ m) : m / 4 ≤ hScale m hm ∧ 3 ≤ hScale m hm := by
  have ⟨hge2, hplr⟩ := hScale_spec m hm
  have hgt : m < 2 * hScale m hm + 6 := by
    by_contra hle; push Not at hle
    have hq := P_LR_thin_le_quarter hge2 hle
    linarith
  omega
private lemma P_BT_hScale_gt_quarter (m : ℕ) (hm : 12 ≤ m) :
    (1 / 4 : ℝ) < P_BT 0 m 0 (hScale m hm) (Nat.cast_nonneg m)
      (by have := (hScale_spec m hm).1; omega) := by
  have hge3 := (hScale_ge_quarter m hm).2
  have hprev_lt : P_LR 0 m 0 ((hScale m hm - 1 : ℕ) : ℤ) (Nat.cast_nonneg m) (by omega) < 1 / 2 := by
    by_contra hge; push Not at hge
    have hmin := Nat.find_min (exists_hScale m hm) (by omega : hScale m hm - 1 < hScale m hm)
    exact hmin ⟨by omega, hge⟩
  have hsum := P_LR_add_P_BT (a := 0) (b := (m : ℤ)) (c := 0) (d := ((hScale m hm - 1 : ℕ) : ℤ))
    (Nat.cast_nonneg m) (by omega)
  have hstep := P_BT_step_down m (hScale m hm) hge3
  linarith
private lemma exists_good_even_scale (M : ℕ) :
    ∃ (k₀ : ℕ) (hk₀ : max 100 (100 * M) ≤ k₀),
      let m := 2 * k₀
      let W₀ := 2 * ((19 * k₀) / 10)
      let h := hScale m (by have := le_trans (le_max_left 100 (100 * M)) hk₀; omega)
      (1 / 2 : ℝ) ≤ P_LR 0 (W₀ : ℤ) 0 (2 * (h : ℤ)) (by omega)
        (by have := (hScale_spec m (by have := le_trans (le_max_left 100 (100 * M)) hk₀; omega)).1; omega) := by
  let r : ℕ → ℝ := fun k => if hk : 6 ≤ k then (hScale (2 * k) (by omega) : ℝ) / (2 * k : ℝ) else 1
  have hr_bounds : ∀ k : ℕ, (1 / 4 : ℝ) ≤ r k ∧ r k ≤ 3 := by
    intro k
    by_cases hk : 6 ≤ k
    · simp only [r, dif_pos hk]
      have h1 := (hScale_ge_quarter (2 * k) (by omega)).1
      have h2 := hScale_le_three (2 * k) (by omega)
      have hpos : (0 : ℝ) < (2 * k : ℝ) := by positivity
      constructor
      · rw [le_div_iff₀ hpos]
        have hnat : (2 * k : ℕ) / 4 ≤ hScale (2 * k) (by omega) := h1
        have hmul : (2 * k : ℕ) ≤ 4 * hScale (2 * k) (by omega) + 3 := by omega
        have hge2 := (hScale_spec (2 * k) (by omega)).1
        have hgt : 2 * k < 2 * hScale (2 * k) (by omega) + 6 := by
          by_contra hle; push Not at hle
          have hq := P_LR_thin_le_quarter hge2 hle
          have hplr := (hScale_spec (2 * k) (by omega)).2
          linarith
        have hcast : ((2 * k : ℕ) : ℝ) ≤ 4 * (hScale (2 * k) (by omega) : ℝ) := by
          have : 2 * k ≤ 4 * hScale (2 * k) (by omega) := by omega
          exact_mod_cast this
        push_cast at hcast ⊢; linarith
      · rw [div_le_iff₀ hpos]
        have hcast : (hScale (2 * k) (by omega) : ℝ) ≤ ((3 * (2 * k) : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at hcast; linarith
    · simp [r, dif_neg hk]; norm_num
  let S : ℕ → Set ℝ := fun N => {x | ∃ k ≥ N, r k = x}
  let a : ℕ → ℝ := fun N => sSup (S N)
  have hS_ne : ∀ N, (S N).Nonempty := fun N => ⟨r N, N, le_rfl, rfl⟩
  have hS_bdd : ∀ N, BddAbove (S N) := fun N => ⟨3, by rintro _ ⟨k, _, rfl⟩; exact (hr_bounds k).2⟩
  have ha_bounds : ∀ N, (1 / 4 : ℝ) ≤ a N ∧ a N ≤ 3 := fun N =>
    ⟨le_trans (hr_bounds N).1 (le_csSup (hS_bdd N) ⟨N, le_rfl, rfl⟩),
     csSup_le (hS_ne N) (by rintro _ ⟨k, _, rfl⟩; exact (hr_bounds k).2)⟩
  let U : ℝ := ⨅ N : ℕ, a N
  have ha_bddB : BddBelow (Set.range a) := ⟨1 / 4, by rintro _ ⟨N, rfl⟩; exact (ha_bounds N).1⟩
  have hU_ge : (1 / 4 : ℝ) ≤ U := le_ciInf (fun N => (ha_bounds N).1)
  have hU_pos : (0 : ℝ) < U := by linarith
  have ha_anti : ∀ N₁ N₂, N₁ ≤ N₂ → a N₂ ≤ a N₁ := fun N₁ N₂ h12 =>
    csSup_le_csSup (hS_bdd N₁) (hS_ne N₂) (fun x ⟨k, hk, hx⟩ => ⟨k, le_trans h12 hk, hx⟩)
  have hexN : ∃ N : ℕ, a N < U * (100 / 99) := by
    by_contra hnot; push Not at hnot
    have : U * (100 / 99) ≤ U := le_ciInf hnot
    linarith
  rcases hexN with ⟨N₁, hN₁⟩
  let N₀ := max N₁ (max 100 (100 * M))
  have haN₀_lt : a N₀ < U * (100 / 99) := lt_of_le_of_lt (ha_anti N₁ N₀ (le_max_left _ _)) hN₁
  have hU_le_aN₀ : U ≤ a N₀ := ciInf_le ha_bddB N₀
  have hexk : ∃ k ≥ N₀, U * (98 / 99) < r k := by
    by_contra hnot; push Not at hnot
    have hle : a N₀ ≤ U * (98 / 99) := csSup_le (hS_ne N₀) (by rintro _ ⟨k, hk, rfl⟩; exact hnot k hk)
    linarith
  rcases hexk with ⟨k₀, hk₀, hrk₀⟩
  refine ⟨k₀, le_trans (le_max_right N₁ _) hk₀, ?_⟩
  dsimp only
  let m := 2 * k₀
  let k₁ := (19 * k₀) / 10
  let W₀ := 2 * k₁
  have hk₀_ge : 100 ≤ k₀ := le_trans (le_max_left 100 (100 * M)) (le_trans (le_max_right N₁ _) hk₀)
  have hk₁_ge_k₀ : k₀ ≤ k₁ := by omega
  have hk₁_ge_N₀ : N₀ ≤ k₁ := le_trans hk₀ hk₁_ge_k₀
  have hrk₁_le : r k₁ ≤ a N₀ := le_csSup (hS_bdd N₀) ⟨k₁, hk₁_ge_N₀, rfl⟩
  have hrk₁_lt : r k₁ < U * (100 / 99) := lt_of_le_of_lt hrk₁_le haN₀_lt
  have hk₀_6 : 6 ≤ k₀ := by omega
  have hk₁_6 : 6 ≤ k₁ := by omega
  simp only [r, dif_pos hk₀_6, dif_pos hk₁_6] at hrk₀ hrk₁_lt
  have hm_pos : (0 : ℝ) < (2 * k₀ : ℝ) := by positivity
  have hW₀_pos : (0 : ℝ) < (2 * k₁ : ℝ) := by positivity
  have h1 : U * (98 / 99) * (2 * k₀ : ℝ) < (hScale (2 * k₀) (by omega) : ℝ) :=
    (lt_div_iff₀ hm_pos).mp hrk₀
  have h2 : (hScale (2 * k₁) (by omega) : ℝ) < U * (100 / 99) * (2 * k₁ : ℝ) :=
    (div_lt_iff₀ hW₀_pos).mp hrk₁_lt
  have hW₀_le : (2 * k₁ : ℝ) ≤ (19 / 10 : ℝ) * (2 * k₀ : ℝ) := by
    have hnat : 10 * (2 * k₁) ≤ 19 * (2 * k₀) := by omega
    have hcast : (10 : ℝ) * (2 * k₁ : ℝ) ≤ 19 * (2 * k₀ : ℝ) := by exact_mod_cast hnat
    linarith
  have hh_lt : (hScale (2 * k₁) (by omega) : ℝ) < 2 * (hScale (2 * k₀) (by omega) : ℝ) := by
    have h3 : U * (100 / 99) * (2 * k₁ : ℝ) ≤ U * (100 / 99) * ((19 / 10) * (2 * k₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hW₀_le (by positivity)
    nlinarith
  have hh_le_nat : hScale W₀ (by omega) ≤ 2 * hScale m (by omega) := by
    have hcast : ((hScale W₀ (by omega) : ℕ) : ℝ) < ((2 * hScale m (by omega) : ℕ) : ℝ) := by
      push_cast; exact hh_lt
    exact le_of_lt (Nat.cast_lt.mp hcast)
  have hspecW := hScale_spec W₀ (by omega)
  refine le_trans hspecW.2 ?_
  have hmono := P_LR_mono_vert (a := 0) (b := (W₀ : ℤ)) (c₁ := 0) (d₁ := (hScale W₀ (by omega) : ℤ))
    (c₂ := 0) (d₂ := (2 * (hScale m (by omega) : ℤ)))
    (by omega) (by have := hspecW.1; omega) (by have := (hScale_spec m (by omega)).1; omega) le_rfl (by omega)
  convert hmono using 2
private lemma explore_tri_deg (in2 in3 c1 c2 c3 : Bool) :
    let d := ([c1 != c2, in2 && (c2 != c3), in3 && (c3 != c1)].filter id).length
    ((!in2 && (c2 != c3)) = false ∧ (!in3 && (c3 != c1)) = false → d = 0 ∨ d = 2) ∧
    ((!in2 && (c2 != c3)) = true ∧ (!in3 && (c3 != c1)) = false → d = 1) := by
  cases in2 <;> cases in3 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide
private def triVertsFinset (t : Tri) : Finset Z2 :=
  {(triVerts t).1, (triVerts t).2.1, (triVerts t).2.2}
private def triVertsSet (L : List Tri) : Finset Z2 :=
  L.foldr (fun t acc => triVertsFinset t ∪ acc) ∅
private lemma mem_triVertsSet {L : List Tri} {u : Z2} :
    u ∈ triVertsSet L ↔ ∃ t ∈ L, u = (triVerts t).1 ∨ u = (triVerts t).2.1 ∨ u = (triVerts t).2.2 := by
  induction L with
  | nil => simp [triVertsSet]
  | cons a t ih =>
    simp only [triVertsSet, List.foldr_cons, Finset.mem_union, triVertsFinset, Finset.mem_insert,
      Finset.mem_singleton, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h⟩
      · rcases ih.mp h with ⟨x, hx, hu⟩; exact ⟨x, Or.inr hx, hu⟩
    · rintro ⟨x, rfl | hx, hu⟩
      · exact Or.inl hu
      · exact Or.inr (ih.mpr ⟨x, hx, hu⟩)
private def explorePad (B : StripSpec) (ω : Z2 → Bool) (u : Z2) : Bool :=
  if B.b < u.1 then false
  else if u ∈ stripSet B then ω u
  else true
private def exploreTriBox (B : StripSpec) : Finset Tri :=
  (Finset.Icc (B.a - 1) B.b ×ˢ Finset.Icc (B.yBot B.b - 1) (B.yTop B.a)) ×ˢ (Finset.univ : Finset Bool)
private lemma mem_exploreTriBox {B : StripSpec} {t : Tri} :
    t ∈ exploreTriBox B ↔
    B.a - 1 ≤ t.1.1 ∧ t.1.1 ≤ B.b ∧ B.yBot B.b - 1 ≤ t.1.2 ∧ t.1.2 ≤ B.yTop B.a := by
  rcases t with ⟨⟨x, y⟩, b⟩; simp [exploreTriBox, and_assoc]
private def exploreDualE (B : StripSpec) (ω : Z2 → Bool) (t₁ t₂ : Tri) : Prop :=
  ∃ u v, (t₂, u, v) ∈ triNbrs t₁ ∧ explorePad B ω u ≠ explorePad B ω v
private def exploreTBR (B : StripSpec) : Tri := ((B.b, B.yBot B.b - 1), false)
private def exploreTTR (B : StripSpec) : Tri := ((B.b, B.yTop B.a), true)
private def IsExplorePath (B : StripSpec) (ω : Z2 → Bool) (L : List Tri) : Prop :=
  L.Nodup ∧ L.head? = some (exploreTBR B) ∧ L.getLast? = some (exploreTTR B) ∧
    (∀ t ∈ L, t ∈ exploreTriBox B) ∧ L.IsChain (exploreDualE B ω)
private lemma explore_deg (B : StripSpec) (ω : Z2 → Bool) {t : Tri} (ht : t ∈ exploreTriBox B) :
    (t = exploreTBR B → ((exploreTriBox B).filter (exploreDualE B ω t)).card = 1) ∧
    (t = exploreTTR B → ((exploreTriBox B).filter (exploreDualE B ω t)).card = 1) ∧
    (t ≠ exploreTBR B → t ≠ exploreTTR B →
      ((exploreTriBox B).filter (exploreDualE B ω t)).card = 0 ∨
      ((exploreTriBox B).filter (exploreDualE B ω t)).card = 2) := by
  let Ymin := B.yBot B.b
  let Ymax := B.yTop B.a
  let ωp := explorePad B ω
  have hYle : Ymin ≤ Ymax := le_trans (B.yBot_anti B.hab) (B.hyt B.a)
  have hωp_R : ∀ u : Z2, B.b < u.1 → ωp u = false := fun u h => by simp [ωp, explorePad, h]
  have hωp_notR_out : ∀ u : Z2, u.1 ≤ B.b → u ∉ stripSet B → ωp u = true := fun u h1 h2 => by
    have h1' : ¬ B.b < u.1 := by omega
    simp [ωp, explorePad, h1', h2]
  have hcard : ((exploreTriBox B).filter (exploreDualE B ω t)).card =
      ((triNbrs t).filter (fun e => decide (e.1 ∈ exploreTriBox B ∧ ωp e.2.1 ≠ ωp e.2.2))).length := by
    have hnd := triNbrs_nodup_fst t
    let Lf := (triNbrs t).filter (fun e => decide (e.1 ∈ exploreTriBox B ∧ ωp e.2.1 ≠ ωp e.2.2))
    have hLf_nd : (Lf.map Prod.fst).Nodup :=
      hnd.sublist (List.Sublist.map Prod.fst List.filter_sublist)
    have hset : (exploreTriBox B).filter (exploreDualE B ω t) = (Lf.map Prod.fst).toFinset := by
      ext t'
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Lf, List.mem_filter,
        decide_eq_true_eq, exploreDualE]
      constructor
      · rintro ⟨ht', u, v, hm, hne⟩; exact ⟨(t', u, v), ⟨hm, ht', hne⟩, rfl⟩
      · rintro ⟨⟨t'', u, v⟩, ⟨hm, ht'', hne⟩, rfl⟩; exact ⟨ht'', u, v, hm, hne⟩
    rw [hset, List.toFinset_card_of_nodup hLf_nd, List.length_map]
  rcases t with ⟨⟨x, y⟩, b⟩
  rcases mem_exploreTriBox.mp ht with ⟨hx1, hx2, hy1, hy2⟩
  dsimp only at hx1 hx2 hy1 hy2
  cases b
  · have hn1 : ((x, y), true) ∈ exploreTriBox B := mem_exploreTriBox.mpr ⟨hx1, hx2, hy1, hy2⟩
    have hin2 : ((x, y - 1), true) ∈ exploreTriBox B ↔ y ≠ Ymin - 1 := by
      rw [mem_exploreTriBox]; dsimp only [Ymin]; omega
    have hin3 : ((x - 1, y), true) ∈ exploreTriBox B ↔ x ≠ B.a - 1 := by
      rw [mem_exploreTriBox]; dsimp only; omega
    have hleft_same : x = B.a - 1 → ωp (x, y) = ωp (x, y + 1) := fun hx => by
      have h1 : (x, y) ∉ stripSet B := fun hm => by have := (mem_stripSet.mp hm).1; dsimp only at this; omega
      have h2 : (x, y + 1) ∉ stripSet B := fun hm => by have := (mem_stripSet.mp hm).1; dsimp only at this; omega
      rw [hωp_notR_out _ (by dsimp only; omega) h1, hωp_notR_out _ (by dsimp only; omega) h2]
    have hbot_diff : y = Ymin - 1 → (ωp (x + 1, y) ≠ ωp (x, y) ↔ x = B.b) := fun hy => by
      have hout_x : (x, y) ∉ stripSet B := fun hm => by
        rcases mem_stripSet.mp hm with ⟨_, hxb, hyb, _⟩
        have := B.yBot_anti hxb; dsimp only [Ymin] at hy; omega
      have h1 : ωp (x, y) = true := hωp_notR_out _ (by dsimp only; omega) hout_x
      by_cases hxb : x = B.b
      · have h2 : ωp (x + 1, y) = false := hωp_R _ (by dsimp only; omega)
        rw [h1, h2]; simp [hxb]
      · have hout_x1 : (x + 1, y) ∉ stripSet B := fun hm => by
          rcases mem_stripSet.mp hm with ⟨_, hx1b, hyb, _⟩
          have := B.yBot_anti hx1b; dsimp only [Ymin] at hy; omega
        have h2 : ωp (x + 1, y) = true := hωp_notR_out _ (by dsimp only; omega) hout_x1
        rw [h1, h2]; simp [hxb]
    rw [hcard, filter_length_map_pred]
    have hmap : ((triNbrs ((x, y), false)).map
        (fun e => decide (e.1 ∈ exploreTriBox B ∧ ωp e.2.1 ≠ ωp e.2.2))) =
        [ωp (x, y + 1) != ωp (x + 1, y),
         decide (y ≠ Ymin - 1) && (ωp (x + 1, y) != ωp (x, y)),
         decide (x ≠ B.a - 1) && (ωp (x, y) != ωp (x, y + 1))] := by
      simp only [triNbrs, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        hn1, hin2, hin3, decide_and_ne, decide_true, Bool.true_and,
        bne_comm_bool (ωp (x, y)) (ωp (x + 1, y))]
    rw [hmap]
    have hdeg := explore_tri_deg (decide (y ≠ Ymin - 1)) (decide (x ≠ B.a - 1))
      (ωp (x, y + 1)) (ωp (x + 1, y)) (ωp (x, y))
    have h3 : (!decide (x ≠ B.a - 1) && (ωp (x, y) != ωp (x, y + 1))) = false := by
      by_cases hx : x = B.a - 1
      · rw [hleft_same hx]; simp [hx]
      · simp [hx]
    have h2iff : (!decide (y ≠ Ymin - 1) && (ωp (x + 1, y) != ωp (x, y))) = true ↔
        ((x, y), false) = exploreTBR B := by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not, bne_iff_ne]
      constructor
      · rintro ⟨hy, hne⟩; simp [exploreTBR, Ymin, hy, (hbot_diff hy).mp hne]
      · intro heq; simp only [exploreTBR, Prod.mk.injEq, and_true] at heq
        exact ⟨heq.2, (hbot_diff heq.2).mpr heq.1⟩
    refine ⟨fun heq => hdeg.2 ⟨h2iff.mpr heq, h3⟩, fun heq => by simp [exploreTTR] at heq,
      fun hne1 _ => hdeg.1 ⟨Bool.eq_false_iff.mpr (fun h => hne1 (h2iff.mp h)), h3⟩⟩
  · have hn1 : ((x, y), false) ∈ exploreTriBox B := mem_exploreTriBox.mpr ⟨hx1, hx2, hy1, hy2⟩
    have hin2 : ((x, y + 1), false) ∈ exploreTriBox B ↔ y ≠ Ymax := by
      rw [mem_exploreTriBox]; dsimp only [Ymax]; omega
    have hin3 : ((x + 1, y), false) ∈ exploreTriBox B ↔ x ≠ B.b := by
      rw [mem_exploreTriBox]; dsimp only; omega
    have hright_same : x = B.b → ωp (x + 1, y + 1) = ωp (x + 1, y) := fun hx => by
      rw [hωp_R (x + 1, y + 1) (by dsimp only; omega), hωp_R (x + 1, y) (by dsimp only; omega)]
    have htop_diff : y = Ymax → (ωp (x, y + 1) ≠ ωp (x + 1, y + 1) ↔ x = B.b) := fun hy => by
      have hout_x : (x, y + 1) ∉ stripSet B := fun hm => by
        rcases mem_stripSet.mp hm with ⟨hxa, _, _, hyt⟩
        have := B.yTop_anti hxa; dsimp only [Ymax] at hy; omega
      have h1 : ωp (x, y + 1) = true := hωp_notR_out _ (by dsimp only; omega) hout_x
      by_cases hxb : x = B.b
      · have h2 : ωp (x + 1, y + 1) = false := hωp_R _ (by dsimp only; omega)
        rw [h1, h2]; simp [hxb]
      · have hout_x1 : (x + 1, y + 1) ∉ stripSet B := fun hm => by
          rcases mem_stripSet.mp hm with ⟨hx1a, _, _, hyt⟩
          have := B.yTop_anti hx1a; dsimp only [Ymax] at hy; omega
        have h2 : ωp (x + 1, y + 1) = true := hωp_notR_out _ (by dsimp only; omega) hout_x1
        rw [h1, h2]; simp [hxb]
    rw [hcard, filter_length_map_pred]
    have hmap : ((triNbrs ((x, y), true)).map
        (fun e => decide (e.1 ∈ exploreTriBox B ∧ ωp e.2.1 ≠ ωp e.2.2))) =
        [ωp (x + 1, y) != ωp (x, y + 1),
         decide (y ≠ Ymax) && (ωp (x, y + 1) != ωp (x + 1, y + 1)),
         decide (x ≠ B.b) && (ωp (x + 1, y + 1) != ωp (x + 1, y))] := by
      simp only [triNbrs, ↓reduceIte, List.map_cons, List.map_nil,
        hn1, hin2, hin3, decide_and_ne, decide_true, Bool.true_and,
        bne_comm_bool (ωp (x, y + 1)) (ωp (x + 1, y)),
        bne_comm_bool (ωp (x + 1, y)) (ωp (x + 1, y + 1))]
    rw [hmap]
    have hdeg := explore_tri_deg (decide (y ≠ Ymax)) (decide (x ≠ B.b))
      (ωp (x + 1, y)) (ωp (x, y + 1)) (ωp (x + 1, y + 1))
    have h3 : (!decide (x ≠ B.b) && (ωp (x + 1, y + 1) != ωp (x + 1, y))) = false := by
      by_cases hx : x = B.b
      · rw [hright_same hx]; simp [hx]
      · simp [hx]
    have h2iff : (!decide (y ≠ Ymax) && (ωp (x, y + 1) != ωp (x + 1, y + 1))) = true ↔
        ((x, y), true) = exploreTTR B := by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not, bne_iff_ne]
      constructor
      · rintro ⟨hy, hne⟩; simp [exploreTTR, Ymax, hy, (htop_diff hy).mp hne]
      · intro heq; simp only [exploreTTR, Prod.mk.injEq, and_true] at heq
        exact ⟨heq.2, (htop_diff heq.2).mpr heq.1⟩
    refine ⟨fun heq => by simp [exploreTBR] at heq, fun heq => hdeg.2 ⟨h2iff.mpr heq, h3⟩,
      fun _ hne2 => hdeg.1 ⟨Bool.eq_false_iff.mpr (fun h => hne2 (h2iff.mp h)), h3⟩⟩
private lemma exists_nodup_chain {α : Type*} [DecidableEq α] {E : α → α → Prop} {S : Finset α}
    {a b : α} {L : List α} (hhead : L.head? = some a) (hlast : L.getLast? = some b)
    (hmem : ∀ x ∈ L, x ∈ S) (hchain : L.IsChain E) :
    ∃ M : List α, M.Nodup ∧ M.head? = some a ∧ M.getLast? = some b ∧
      (∀ x ∈ M, x ∈ S) ∧ M.IsChain E := by
  suffices hlen : ∀ n : ℕ, ∀ L : List α, L.length ≤ n → L.head? = some a → L.getLast? = some b →
      (∀ x ∈ L, x ∈ S) → L.IsChain E →
      ∃ M : List α, M.Nodup ∧ M.head? = some a ∧ M.getLast? = some b ∧
        (∀ x ∈ M, x ∈ S) ∧ M.IsChain E from hlen L.length L le_rfl hhead hlast hmem hchain
  intro n
  induction n with
  | zero => intro L hle hh; cases L with | nil => simp at hh | cons _ _ => simp at hle
  | succ k ih =>
    intro L hle hh hl hm hc
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hh, hl, hm, hc⟩
    ·
      have hex_dup : ∃ (p1 : List α) (x : α) (p2 p3 : List α), L = p1 ++ (x :: p2) ++ (x :: p3) := by
        clear hle hh hl hm hc ih
        induction L with
        | nil => exact absurd List.nodup_nil hnd
        | cons y ys ihy =>
          rw [List.nodup_cons] at hnd
          by_cases hy : y ∈ ys
          · rcases List.append_of_mem hy with ⟨r1, r2, rfl⟩
            exact ⟨[], y, r1, r2, by simp⟩
          · have hnd' : ¬ ys.Nodup := fun h => hnd ⟨hy, h⟩
            rcases ihy hnd' with ⟨p1, x, p2, p3, rfl⟩
            exact ⟨y :: p1, x, p2, p3, by simp [List.append_assoc]⟩
      rcases hex_dup with ⟨p1, x, p2, p3, hLeq⟩
      let L' : List α := p1 ++ (x :: p3)
      have hlen' : L'.length ≤ k := by
        have h1 : L.length = p1.length + 1 + p2.length + 1 + p3.length := by
          rw [hLeq]; simp; omega
        have h2 : L'.length = p1.length + 1 + p3.length := by simp [L']; omega
        omega
      have hh' : L'.head? = some a := by
        rw [hLeq] at hh
        cases p1 with
        | nil => simpa [L'] using hh
        | cons z zs => simpa [L'] using hh
      have hl' : L'.getLast? = some b := by
        rw [hLeq] at hl
        have hne : (x :: p3) ≠ [] := List.cons_ne_nil _ _
        have h1 : (p1 ++ (x :: p2) ++ (x :: p3)).getLast? = (x :: p3).getLast? :=
          List.getLast?_append_of_ne_nil _ hne
        have h2 : (p1 ++ (x :: p3)).getLast? = (x :: p3).getLast? :=
          List.getLast?_append_of_ne_nil _ hne
        rw [h2, ← h1]; exact hl
      have hm' : ∀ y ∈ L', y ∈ S := by
        intro y hy
        apply hm
        rw [hLeq]
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact List.mem_append_left _ (List.mem_append_left _ hy1)
        · exact List.mem_append_right _ hy2
      have hc' : L'.IsChain E := by
        rw [hLeq] at hc
        have h_12 : (p1 ++ (x :: p2)).IsChain E := (List.isChain_append.mp hc).1
        have h_3 : (x :: p3).IsChain E := (List.isChain_append.mp hc).2.1
        have h_1 : p1.IsChain E := (List.isChain_append.mp h_12).1
        have h_link : ∀ u ∈ p1.getLast?, ∀ v ∈ (x :: p3).head?, E u v := by
          intro u hu v hv
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv; subst hv
          exact (List.isChain_append.mp h_12).2.2 u hu x rfl
        exact List.isChain_append.mpr ⟨h_1, h_3, h_link⟩
      exact ih L' hlen' hh' hl' hm' hc'
private lemma explore_exists (B : StripSpec) (ω : Z2 → Bool) :
    ∃ L : List Tri, IsExplorePath B ω L := by
  let T := exploreTriBox B
  let E := exploreDualE B ω
  let t0 := exploreTBR B
  let t1 := exploreTTR B
  have hYle : B.yBot B.b ≤ B.yTop B.a := le_trans (B.yBot_anti B.hab) (B.hyt B.a)
  have ht0_in : t0 ∈ T := mem_exploreTriBox.mpr ⟨by dsimp [t0, exploreTBR]; have := B.hab; omega,
    le_rfl, le_rfl, by dsimp [t0, exploreTBR]; omega⟩
  have hsymm : ∀ a b, E a b → E b a := fun _ _ ⟨u, v, hm, hne⟩ => ⟨u, v, triNbrs_symm hm, hne⟩
  have hirrefl : ∀ a, ¬ E a a := fun ⟨⟨x, y⟩, b⟩ ⟨_, _, hm, _⟩ => by cases b <;> simp [triNbrs] at hm
  let Reach : Tri → Prop := fun t =>
    ∃ L : List Tri, L.head? = some t0 ∧ L.getLast? = some t ∧ (∀ x ∈ L, x ∈ T) ∧ L.IsChain E
  let Comp : Finset Tri := T.filter Reach
  have ht0_comp : t0 ∈ Comp := Finset.mem_filter.mpr ⟨ht0_in, [t0], rfl, rfl, by simp [ht0_in], List.isChain_singleton _⟩
  have hComp_closed : ∀ a ∈ Comp, ∀ b ∈ T, E a b → b ∈ Comp := by
    intro a ha b hb he
    rcases (Finset.mem_filter.mp ha).2 with ⟨L, hLh, hLl, hLm, hLc⟩
    have hLne : L ≠ [] := by intro h; simp [h] at hLh
    refine Finset.mem_filter.mpr ⟨hb, L ++ [b], by rwa [List.head?_append_of_ne_nil _ hLne], by simp, ?_, ?_⟩
    · intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hLm x h
      · simp at h; subst h; exact hb
    · rw [List.isChain_append]
      refine ⟨hLc, List.isChain_singleton b, fun u hu v hv => ?_⟩
      rw [hLl] at hu; simp only [Option.mem_def, Option.some.injEq] at hu; subst hu
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hv; subst hv; exact he
  have hdeg_eq : ∀ t ∈ Comp, (Comp.filter (E t)).card = (T.filter (E t)).card := fun t ht => by
    congr 1; ext t'; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(Finset.mem_filter.mp h1).1, h2⟩, fun ⟨h1, h2⟩ => ⟨hComp_closed t ht t' h1 h2, h2⟩⟩
  have ht1_comp : t1 ∈ Comp := by
    by_contra hnot
    have heven := handshaking_even_sum_deg Comp E hsymm hirrefl
    have hsplit : ∑ u ∈ Comp, (Comp.filter (E u)).card =
        (Comp.filter (E t0)).card + ∑ u ∈ Comp.erase t0, (Comp.filter (E u)).card :=
      (Finset.add_sum_erase Comp _ ht0_comp).symm
    have ht0_deg : (Comp.filter (E t0)).card = 1 := by
      rw [hdeg_eq t0 ht0_comp]; exact (explore_deg B ω ht0_in).1 rfl
    have hrest_even : Even (∑ u ∈ Comp.erase t0, (Comp.filter (E u)).card) := by
      refine Finset.sum_induction _ (fun n => Even n) (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ ?_
      intro u hu
      have huC := Finset.mem_of_mem_erase hu
      have hne0 := Finset.ne_of_mem_erase hu
      have hne1 : u ≠ t1 := fun heq => hnot (heq ▸ huC)
      rw [hdeg_eq u huC]
      rcases (explore_deg B ω (Finset.mem_filter.mp huC).1).2.2 hne0 hne1 with h0 | h2
      · rw [h0]; exact ⟨0, rfl⟩
      · rw [h2]; exact ⟨1, rfl⟩
    rw [hsplit, ht0_deg] at heven
    rcases hrest_even with ⟨a, ha⟩; rcases heven with ⟨b, hb⟩; omega
  rcases (Finset.mem_filter.mp ht1_comp).2 with ⟨L, hLh, hLl, hLm, hLc⟩
  exact exists_nodup_chain hLh hLl hLm hLc
private lemma explore_unique (B : StripSpec) (ω : Z2 → Bool) {L₁ L₂ : List Tri}
    (h1 : IsExplorePath B ω L₁) (h2 : IsExplorePath B ω L₂) : L₁ = L₂ := by
  let T := exploreTriBox B
  let E := exploreDualE B ω
  let t0 := exploreTBR B
  let t1 := exploreTTR B
  have hsymm : ∀ a b, E a b → E b a := fun _ _ ⟨u, v, hm, hne⟩ => ⟨u, v, triNbrs_symm hm, hne⟩
  have hgen : ∀ (M₁ M₂ : List Tri) (a : Tri) (prev : Option Tri),
      M₁.Nodup → M₂.Nodup →
      M₁.head? = some a → M₂.head? = some a →
      M₁.getLast? = some t1 → M₂.getLast? = some t1 →
      (∀ t ∈ M₁, t ∈ T) → (∀ t ∈ M₂, t ∈ T) →
      M₁.IsChain E → M₂.IsChain E →
      (prev = none → a = t0) →
      (∀ p, prev = some p → p ∈ T ∧ E a p ∧ p ∉ M₁ ∧ p ∉ M₂) →
      M₁ = M₂ := by
    intro M₁
    induction M₁ with
    | nil => intro _ _ _ _ _ hh; simp at hh
    | cons x r₁ ih =>
      intro M₂ a prev hnd1 hnd2 hh1 hh2 hl1 hl2 hm1 hm2 hc1 hc2 hnone hsome
      simp only [List.head?_cons, Option.some.injEq] at hh1; subst hh1
      cases M₂ with
      | nil => simp at hh2
      | cons y r₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hh2; subst y
        by_cases hxt1 : x = t1
        · subst hxt1
          have hr1 : r₁ = [] := by
            cases r₁ with
            | nil => rfl
            | cons z zs =>
              have hmem : t1 ∈ z :: zs := List.mem_of_getLast? (by simpa using hl1)
              exact absurd hmem (List.nodup_cons.mp hnd1).1
          have hr2 : r₂ = [] := by
            cases r₂ with
            | nil => rfl
            | cons z zs =>
              have hmem : t1 ∈ z :: zs := List.mem_of_getLast? (by simpa using hl2)
              exact absurd hmem (List.nodup_cons.mp hnd2).1
          rw [hr1, hr2]
        · cases r₁ with
          | nil => simp at hl1; exact absurd hl1 hxt1
          | cons b₁ s₁ =>
            cases r₂ with
            | nil => simp at hl2; exact absurd hl2 hxt1
            | cons b₂ s₂ =>
              have hxT : x ∈ T := hm1 x List.mem_cons_self
              have hb1T : b₁ ∈ T := hm1 b₁ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hb2T : b₂ ∈ T := hm2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              have he1 : E x b₁ := (List.isChain_cons_cons.mp hc1).1
              have he2 : E x b₂ := (List.isChain_cons_cons.mp hc2).1
              have hb1_in : b₁ ∈ T.filter (E x) := Finset.mem_filter.mpr ⟨hb1T, he1⟩
              have hb2_in : b₂ ∈ T.filter (E x) := Finset.mem_filter.mpr ⟨hb2T, he2⟩
              have hbeq : b₁ = b₂ := by
                cases prev with
                | none =>
                  have hx0 : x = t0 := hnone rfl
                  have hcard1 : (T.filter (E x)).card = 1 := (explore_deg B ω hxT).1 hx0
                  exact Finset.card_le_one.mp (le_of_eq hcard1) b₁ hb1_in b₂ hb2_in
                | some p =>
                  rcases hsome p rfl with ⟨hpT, hep, hp1, hp2⟩
                  have hp_in : p ∈ T.filter (E x) := Finset.mem_filter.mpr ⟨hpT, hep⟩
                  have hb1_ne : b₁ ≠ p := fun h => hp1 (by rw [← h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  have hb2_ne : b₂ ≠ p := fun h => hp2 (by rw [← h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  have hcard_le2 : (T.filter (E x)).card ≤ 2 := by
                    by_cases hx0 : x = t0
                    · have h1 : (T.filter (E x)).card = 1 := (explore_deg B ω hxT).1 hx0; omega
                    · have h02 : (T.filter (E x)).card = 0 ∨ (T.filter (E x)).card = 2 :=
                        (explore_deg B ω hxT).2.2 hx0 hxt1
                      rcases h02 with h0 | h2 <;> omega
                  by_contra hne
                  have hsub : ({p, b₁, b₂} : Finset Tri) ⊆ T.filter (E x) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption
                  have hcard3 : ({p, b₁, b₂} : Finset Tri).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                    · simp [hne]
                    · simp [hb1_ne.symm, hb2_ne.symm]
                  have := Finset.card_le_card hsub
                  omega
              subst hbeq
              have htail : b₁ :: s₁ = b₁ :: s₂ := ih (b₁ :: s₂) b₁ (some x)
                (List.nodup_cons.mp hnd1).2 (List.nodup_cons.mp hnd2).2
                rfl rfl (by simpa using hl1) (by simpa using hl2)
                (fun t ht => hm1 t (List.mem_cons_of_mem _ ht))
                (fun t ht => hm2 t (List.mem_cons_of_mem _ ht))
                (List.isChain_cons_cons.mp hc1).2 (List.isChain_cons_cons.mp hc2).2
                (fun h => by simp at h)
                (fun p hp => by
                  simp only [Option.some.injEq] at hp; subst hp
                  exact ⟨hxT, hsymm _ _ he1, (List.nodup_cons.mp hnd1).1, (List.nodup_cons.mp hnd2).1⟩)
              rw [htail]
  exact hgen L₁ L₂ t0 none h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2 h2.2.2.2.2 (fun _ => rfl) (fun _ h => by simp at h)
private lemma isExplorePath_dependsOn (B : StripSpec) (L : List Tri) :
    DependsOnZ2 (triVertsSet L ∩ stripSet B) (fun ω => IsExplorePath B ω L) := by
  have hdir : ∀ ω₁ ω₂ : Z2 → Bool, (∀ u ∈ triVertsSet L ∩ stripSet B, ω₁ u = ω₂ u) →
      IsExplorePath B ω₁ L → IsExplorePath B ω₂ L := by
    intro ω₁ ω₂ heq ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, isChain_imp_of_mem h5 fun t₁ t₂ ht₁ _ ⟨u, v, hm, hne⟩ => ?_⟩
    have huv := tri_edge_in_verts hm
    have huL : u ∈ triVertsSet L := mem_triVertsSet.mpr ⟨t₁, ht₁, huv.1⟩
    have hvL : v ∈ triVertsSet L := mem_triVertsSet.mpr ⟨t₁, ht₁, huv.2⟩
    have hpad : ∀ w ∈ triVertsSet L, explorePad B ω₁ w = explorePad B ω₂ w := fun w hw => by
      unfold explorePad
      split_ifs with h1 h2
      · rfl
      · exact heq w (Finset.mem_inter.mpr ⟨hw, h2⟩)
      · rfl
    exact ⟨u, v, hm, by rwa [← hpad u huL, ← hpad v hvL]⟩
  intro ω₁ ω₂ heq
  exact ⟨hdir ω₁ ω₂ heq, hdir ω₂ ω₁ (fun u hu => (heq u hu).symm)⟩
private lemma explore_chain_paths (B : StripSpec) (ω : Z2 → Bool)
    {M : List Tri} {t0 t1 : Tri} (hh : M.head? = some t0) (hl : M.getLast? = some t1)
    (hc : M.IsChain (exploreDualE B ω))
    {u0 v0 : Z2}
    (hu0 : u0 = (triVerts t0).1 ∨ u0 = (triVerts t0).2.1 ∨ u0 = (triVerts t0).2.2)
    (hv0 : v0 = (triVerts t0).1 ∨ v0 = (triVerts t0).2.1 ∨ v0 = (triVerts t0).2.2)
    (hωu0 : explorePad B ω u0 = true) (hωv0 : explorePad B ω v0 = false) :
    ∃ u1 v1,
      (u1 = (triVerts t1).1 ∨ u1 = (triVerts t1).2.1 ∨ u1 = (triVerts t1).2.2) ∧
      (v1 = (triVerts t1).1 ∨ v1 = (triVerts t1).2.1 ∨ v1 = (triVerts t1).2.2) ∧
      explorePad B ω u1 = true ∧ explorePad B ω v1 = false ∧
      (∃ Pt : List Z2, Pt.head? = some u0 ∧ Pt.getLast? = some u1 ∧
        (∀ x ∈ Pt, x ∈ triVertsSet M ∧ explorePad B ω x = true) ∧ Pt.IsChain adjT) ∧
      (∃ Pf : List Z2, Pf.head? = some v0 ∧ Pf.getLast? = some v1 ∧
        (∀ x ∈ Pf, x ∈ triVertsSet M ∧ explorePad B ω x = false) ∧ Pf.IsChain adjT) := by
  induction M generalizing t0 u0 v0 with
  | nil => simp at hh
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      exact ⟨u0, v0, hu0, hv0, hωu0, hωv0,
        ⟨[u0], rfl, rfl, by simp [mem_triVertsSet, hu0, hωu0], List.isChain_singleton _⟩,
        ⟨[v0], rfl, rfl, by simp [mem_triVertsSet, hv0, hωv0], List.isChain_singleton _⟩⟩
    | cons b bs =>
      rcases List.isChain_cons_cons.mp hc with ⟨⟨e1, e2, hm_ab, hne_e⟩, hrest⟩
      have hl' : (b :: bs).getLast? = some t1 := by simpa using hl
      have he_in_a := tri_edge_in_verts hm_ab
      have he_in_b := tri_edge_in_verts (triNbrs_symm hm_ab)
      have hstep : ∃ u' v',
          (u' = (triVerts b).1 ∨ u' = (triVerts b).2.1 ∨ u' = (triVerts b).2.2) ∧
          (v' = (triVerts b).1 ∨ v' = (triVerts b).2.1 ∨ v' = (triVerts b).2.2) ∧
          explorePad B ω u' = true ∧ explorePad B ω v' = false ∧
          (u' = u0 ∨ adjT u0 u') ∧ (v' = v0 ∨ adjT v0 v') := by
        cases h1 : explorePad B ω e1 <;> cases h2 : explorePad B ω e2
        · exact absurd (h1.trans h2.symm) hne_e
        · refine ⟨e2, e1, he_in_b.2, he_in_b.1, h2, h1, ?_, ?_⟩
          · by_cases heq : e2 = u0
            · exact Or.inl heq
            · exact Or.inr (tri_verts_adjT a u0 e2 hu0 he_in_a.2 (Ne.symm heq))
          · by_cases heq : e1 = v0
            · exact Or.inl heq
            · exact Or.inr (tri_verts_adjT a v0 e1 hv0 he_in_a.1 (Ne.symm heq))
        · refine ⟨e1, e2, he_in_b.1, he_in_b.2, h1, h2, ?_, ?_⟩
          · by_cases heq : e1 = u0
            · exact Or.inl heq
            · exact Or.inr (tri_verts_adjT a u0 e1 hu0 he_in_a.1 (Ne.symm heq))
          · by_cases heq : e2 = v0
            · exact Or.inl heq
            · exact Or.inr (tri_verts_adjT a v0 e2 hv0 he_in_a.2 (Ne.symm heq))
        · exact absurd (h1.trans h2.symm) hne_e
      rcases hstep with ⟨u', v', hu'b, hv'b, hωu', hωv', hstepU, hstepV⟩
      rcases ih rfl hl' hrest hu'b hv'b hωu' hωv' with
        ⟨u1, v1, hu1, hv1, hωu1, hωv1, ⟨Pt, hPth, hPtl, hPtm, hPtc⟩, ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩⟩
      have hsubM : ∀ x, x ∈ triVertsSet (b :: bs) → x ∈ triVertsSet (a :: b :: bs) := fun x hx => by
        rcases mem_triVertsSet.mp hx with ⟨t, ht, hvt⟩
        exact mem_triVertsSet.mpr ⟨t, List.mem_cons_of_mem _ ht, hvt⟩
      refine ⟨u1, v1, hu1, hv1, hωu1, hωv1, ?_, ?_⟩
      · rcases hstepU with rfl | hadj
        · exact ⟨Pt, hPth, hPtl, fun x hx => ⟨hsubM x (hPtm x hx).1, (hPtm x hx).2⟩, hPtc⟩
        · have hPtne : Pt ≠ [] := by intro h; simp [h] at hPth
          refine ⟨u0 :: Pt, rfl, by rwa [List.getLast?_cons_of_ne_nil hPtne], ?_, ?_⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨mem_triVertsSet.mpr ⟨a, List.mem_cons_self, hu0⟩, hωu0⟩
            · exact ⟨hsubM x (hPtm x hx').1, (hPtm x hx').2⟩
          · cases Pt with
            | nil => contradiction
            | cons p0 ps =>
              simp only [List.head?_cons, Option.some.injEq] at hPth; subst hPth
              exact List.isChain_cons_cons.mpr ⟨hadj, hPtc⟩
      · rcases hstepV with rfl | hadj
        · exact ⟨Pf, hPfh, hPfl, fun x hx => ⟨hsubM x (hPfm x hx).1, (hPfm x hx).2⟩, hPfc⟩
        · have hPfne : Pf ≠ [] := by intro h; simp [h] at hPfh
          refine ⟨v0 :: Pf, rfl, by rwa [List.getLast?_cons_of_ne_nil hPfne], ?_, ?_⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨mem_triVertsSet.mpr ⟨a, List.mem_cons_self, hv0⟩, hωv0⟩
            · exact ⟨hsubM x (hPfm x hx').1, (hPfm x hx').2⟩
          · cases Pf with
            | nil => contradiction
            | cons p0 ps =>
              simp only [List.head?_cons, Option.some.injEq] at hPfh; subst hPfh
              exact List.isChain_cons_cons.mpr ⟨hadj, hPfc⟩
private def GoodExplore (B : StripSpec) (ω : Z2 → Bool) (L : List Tri) : Prop :=
  IsExplorePath B ω L ∧ ∀ t ∈ L, B.a ≤ t.1.1
private lemma goodExplore_extract_BT (B : StripSpec) (ω : Z2 → Bool) {L : List Tri}
    (hG : GoodExplore B ω L) :
    ∃ γ : List Z2, ∃ u v : Z2, u.2 = B.yBot u.1 ∧ v.2 = B.yTop v.1 ∧
      γ.head? = some u ∧ γ.getLast? = some v ∧
      (∀ x ∈ γ, x ∈ triVertsSet L ∧ x ∈ stripSet B ∧ ω x = true) ∧ γ.IsChain adjT := by
  rcases hG with ⟨⟨_, hLh, hLl, hLm, hLc⟩, hgeA⟩
  let Ymin := B.yBot B.b
  let Ymax := B.yTop B.a
  have hYle : Ymin ≤ Ymax := le_trans (B.yBot_anti B.hab) (B.hyt B.a)
  let u0 : Z2 := (B.b, Ymin - 1)
  let v0 : Z2 := (B.b + 1, Ymin - 1)
  have hu0_v : u0 = (triVerts (exploreTBR B)).1 ∨ u0 = (triVerts (exploreTBR B)).2.1 ∨
      u0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inr (by simp [triVerts, exploreTBR, u0, Ymin]))
  have hv0_v : v0 = (triVerts (exploreTBR B)).1 ∨ v0 = (triVerts (exploreTBR B)).2.1 ∨
      v0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inl (by simp [triVerts, exploreTBR, v0, Ymin]))
  have hωu0 : explorePad B ω u0 = true := by
    have hout : u0 ∉ stripSet B := fun hm => by
      have := (mem_stripSet.mp hm).2.2.1; dsimp [u0, Ymin] at this; omega
    simp [explorePad, u0, hout]
  have hωv0 : explorePad B ω v0 = false := by simp [explorePad, v0]
  rcases explore_chain_paths B ω hLh hLl hLc hu0_v hv0_v hωu0 hωv0 with
    ⟨u1, _, hu1, _, _, _, ⟨Pt, hPth, hPtl, hPtm, hPtc⟩, _⟩
  let target : Z2 := (B.b, Ymax + 1)
  have htar_v : target = (triVerts (exploreTTR B)).1 ∨ target = (triVerts (exploreTTR B)).2.1 ∨
      target = (triVerts (exploreTTR B)).2.2 := Or.inl (by simp [triVerts, exploreTTR, target, Ymax])
  have hωtar : explorePad B ω target = true := by
    have hout : target ∉ stripSet B := fun hm => by
      have h1 : Ymax + 1 ≤ B.yTop B.b := (mem_stripSet.mp hm).2.2.2
      have h2 := B.yTop_anti B.hab
      dsimp only [Ymax] at h1; omega
    simp [explorePad, target, hout]
  have htar_inL : target ∈ triVertsSet L :=
    mem_triVertsSet.mpr ⟨exploreTTR B, List.mem_of_getLast? hLl, htar_v⟩
  have ⟨Pt', hPt'h, hPt'l, hPt'm, hPt'c⟩ : ∃ Pt' : List Z2,
      Pt'.head? = some u0 ∧ Pt'.getLast? = some target ∧
      (∀ x ∈ Pt', x ∈ triVertsSet L ∧ explorePad B ω x = true) ∧ Pt'.IsChain adjT := by
    by_cases heq : u1 = target
    · exact ⟨Pt, hPth, heq ▸ hPtl, hPtm, hPtc⟩
    · have hadj : adjT u1 target := tri_verts_adjT (exploreTTR B) u1 target hu1 htar_v heq
      have hPtne : Pt ≠ [] := by intro h; simp [h] at hPth
      refine ⟨Pt ++ [target], by rwa [List.head?_append_of_ne_nil _ hPtne], by simp, ?_, ?_⟩
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hPtm x h
        · simp at h; subst h; exact ⟨htar_inL, hωtar⟩
      · rw [List.isChain_append]
        refine ⟨hPtc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [hPtl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb; exact hadj
  have hPt'_x : ∀ x ∈ Pt', B.a ≤ x.1 ∧ x.1 ≤ B.b := fun x hx => by
    have ⟨hxL, hωx⟩ := hPt'm x hx
    have hle : x.1 ≤ B.b := by
      by_contra hgt; push Not at hgt
      have : explorePad B ω x = false := by simp [explorePad, hgt]
      rw [this] at hωx; cases hωx
    have hge : B.a ≤ x.1 := by
      rcases mem_triVertsSet.mp hxL with ⟨t, htL, hvt⟩
      have ht_ge := hgeA t htL
      rcases t with ⟨⟨tx, ty⟩, bt⟩
      cases bt <;> simp only [triVerts, Bool.false_eq_true, ↓reduceIte] at hvt <;>
        rcases hvt with rfl | rfl | rfl <;> dsimp only at ht_ge ⊢ <;> omega
    exact ⟨hge, hle⟩
  have htar_top : B.yTop target.1 < target.2 := by
    have := B.yTop_anti B.hab; dsimp [target, Ymax]; omega
  have hu0_bot : u0.2 < B.yBot u0.1 := by dsimp [u0, Ymin]; omega
  rcases path_first_hit_dropLast (T := fun w => B.yTop w.1 < w.2) hPt'h hPt'l htar_top hPt'c with
    ⟨Q1, wT, hQ1p, hQ1h, hQ1l, hwTt, hQ1drop, hQ1c⟩
  have hQ1rev_h : Q1.reverse.head? = some wT := by rwa [List.head?_reverse]
  have hQ1rev_l : Q1.reverse.getLast? = some u0 := by rwa [List.getLast?_reverse]
  have hQ1rev_c : Q1.reverse.IsChain adjT :=
    List.isChain_reverse.mpr (hQ1c.imp fun _ _ h => adjT_symm h)
  rcases path_first_hit_dropLast (T := fun w => w.2 < B.yBot w.1) hQ1rev_h hQ1rev_l hu0_bot hQ1rev_c with
    ⟨Q2rev, wB, hQ2p, hQ2h, hQ2l, hwBb, hQ2drop, hQ2c⟩
  have hQ2rev_ne : Q2rev ≠ [] := by intro h; simp [h] at hQ2h
  have hQ2rev_eq : Q2rev = Q2rev.dropLast ++ [wB] := by
    have hgl := List.dropLast_append_getLast hQ2rev_ne
    have hlast : Q2rev.getLast hQ2rev_ne = wB := by
      rw [List.getLast?_eq_some_getLast hQ2rev_ne] at hQ2l; exact Option.some.inj hQ2l
    rw [← hlast]; exact hgl.symm
  let midR := Q2rev.dropLast.reverse
  have hQ2_eq : Q2rev.reverse = wB :: midR := by conv_lhs => rw [hQ2rev_eq]; simp [midR]
  have hmidR_ne : midR ≠ [] := by
    intro hnil
    have : Q2rev.dropLast = [] := by simpa [midR] using hnil
    rw [this, List.nil_append] at hQ2rev_eq
    rw [hQ2rev_eq] at hQ2h; simp at hQ2h; subst hQ2h
    have := B.hyt wB.1; omega
  have hmidR_last : midR.getLast? = some wT := by
    have h1 : Q2rev.reverse.getLast? = some wT := by rwa [List.getLast?_reverse]
    rw [hQ2_eq, List.getLast?_cons_of_ne_nil hmidR_ne] at h1; exact h1
  let mid := midR.dropLast
  have hmidR_eq : midR = mid ++ [wT] := by
    have hgl := List.dropLast_append_getLast hmidR_ne
    have hlast : midR.getLast hmidR_ne = wT := by
      rw [List.getLast?_eq_some_getLast hmidR_ne] at hmidR_last; exact Option.some.inj hmidR_last
    rw [← hlast]; exact hgl.symm
  have hQ2_c : (wB :: (mid ++ [wT])).IsChain adjT := by
    have h := List.isChain_reverse.mpr (hQ2c.imp fun _ _ h => adjT_symm h)
    rwa [hQ2_eq, hmidR_eq] at h
  have hmid_ne : mid ≠ [] := by
    intro hnil; rw [hnil, List.nil_append] at hQ2_c
    have hadj := (List.isChain_cons_cons.mp hQ2_c).1
    have h1 := B.step_yBot hadj hwBb
    have h2 := B.hyt wT.1; omega
  have hmid_sub_Q1drop : ∀ x ∈ mid, x ∈ Q1.dropLast := by
    intro x hx
    rcases hQ2p with ⟨Rtail, hRtail⟩
    have hQ1_eq : Q1 = Rtail.reverse ++ (wB :: mid ++ [wT]) := by
      have h := congrArg List.reverse hRtail
      simp only [List.reverse_reverse, List.reverse_append] at h
      rw [hQ2_eq, hmidR_eq] at h
      simpa [List.append_assoc] using h.symm
    have hQ1drop_eq : Q1.dropLast = Rtail.reverse ++ (wB :: mid) := by
      have h1 : Q1 = (Rtail.reverse ++ (wB :: mid)) ++ [wT] := by rw [hQ1_eq]; simp [List.append_assoc]
      rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
    rw [hQ1drop_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have hmid_sub_Q2drop : ∀ x ∈ mid, x ∈ Q2rev.dropLast := fun x hx =>
    List.mem_reverse.mp (by change x ∈ midR; rw [hmidR_eq]; exact List.mem_append_left _ hx)
  have hmid_mem : ∀ x ∈ mid, x ∈ triVertsSet L ∧ x ∈ stripSet B ∧ ω x = true := by
    intro x hx
    have hnotT : ¬ B.yTop x.1 < x.2 := hQ1drop x (hmid_sub_Q1drop x hx)
    have hnotB : ¬ x.2 < B.yBot x.1 := hQ2drop x (hmid_sub_Q2drop x hx)
    have hxPt' : x ∈ Pt' := hQ1p.subset (List.dropLast_subset _ (hmid_sub_Q1drop x hx))
    have ⟨hxL, hωpx⟩ := hPt'm x hxPt'
    have ⟨hgeA', hleB'⟩ := hPt'_x x hxPt'
    have hxB : x ∈ stripSet B := mem_stripSet.mpr ⟨hgeA', hleB', by omega, by omega⟩
    have hωx : ω x = true := by
      have hgt : ¬ B.b < x.1 := by omega
      simpa [explorePad, hgt, hxB] using hωpx
    exact ⟨hxL, hxB, hωx⟩
  cases hmeq : mid with
  | nil => contradiction
  | cons m0 ms =>
    obtain ⟨m1, hm1l⟩ : ∃ m1, mid.getLast? = some m1 :=
      ⟨mid.getLast hmid_ne, List.getLast?_eq_some_getLast hmid_ne⟩
    have hm0_s := mem_stripSet.mp (hmid_mem m0 (by rw [hmeq]; exact List.mem_cons_self)).2.1
    have hm1_s := mem_stripSet.mp (hmid_mem m1 (List.mem_of_getLast? hm1l)).2.1
    have hadj_B : adjT wB m0 := by
      rw [hmeq, List.cons_append] at hQ2_c; exact (List.isChain_cons_cons.mp hQ2_c).1
    have hmid_wT_c : (mid ++ [wT]).IsChain adjT := by
      have h2 := (List.isChain_cons_cons.mp (by rwa [hmeq, List.cons_append] at hQ2_c)).2
      rwa [← List.cons_append, ← hmeq] at h2
    have hadj_T : adjT m1 wT := (List.isChain_append.mp hmid_wT_c).2.2 m1 hm1l wT rfl
    have hm0_bot : m0.2 = B.yBot m0.1 := by have := B.step_yBot hadj_B hwBb; omega
    have hm1_top : m1.2 = B.yTop m1.1 := by have := B.step_yTop (adjT_symm hadj_T) hwTt; omega
    exact ⟨mid, m0, m1, hm0_bot, hm1_top, by simp [hmeq], hm1l, hmid_mem, (List.isChain_append.mp hmid_wT_c).1⟩
private lemma crossBT_implies_goodExplore (B : StripSpec) (ω : Z2 → Bool) {L : List Tri}
    (hE : IsExplorePath B ω L) (hBT : CrossBT B true ω) : GoodExplore B ω L := by
  refine ⟨hE, ?_⟩
  intro t htL
  by_contra hlt; push Not at hlt
  rcases hE with ⟨_, hLh, _, hLm, hLc⟩
  have ht_box := mem_exploreTriBox.mp (hLm t htL)
  have htx : t.1.1 = B.a - 1 := by omega
  rcases List.append_of_mem htL with ⟨L1, L2, hLeq⟩
  let M := L1 ++ [t]
  have hMh : M.head? = some (exploreTBR B) := by
    cases L1 with
    | nil => simp [M] at hLeq ⊢; rw [hLeq] at hLh; simpa using hLh
    | cons z zs => rw [hLeq] at hLh; simpa [M] using hLh
  have hMl : M.getLast? = some t := by simp [M]
  have hMc : M.IsChain (exploreDualE B ω) := by
    have h1 : L = M ++ L2 := by simp [M, hLeq]
    rw [h1] at hLc; exact (List.isChain_append.mp hLc).1
  let Ymin := B.yBot B.b
  let u0 : Z2 := (B.b, Ymin - 1)
  let v0 : Z2 := (B.b + 1, Ymin - 1)
  have hu0_v : u0 = (triVerts (exploreTBR B)).1 ∨ u0 = (triVerts (exploreTBR B)).2.1 ∨
      u0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inr (by simp [triVerts, exploreTBR, u0, Ymin]))
  have hv0_v : v0 = (triVerts (exploreTBR B)).1 ∨ v0 = (triVerts (exploreTBR B)).2.1 ∨
      v0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inl (by simp [triVerts, exploreTBR, v0, Ymin]))
  have hωu0 : explorePad B ω u0 = true := by
    have hout : u0 ∉ stripSet B := fun hm => by
      have := (mem_stripSet.mp hm).2.2.1; dsimp [u0, Ymin] at this; omega
    simp [explorePad, u0, hout]
  have hωv0 : explorePad B ω v0 = false := by simp [explorePad, v0]
  rcases explore_chain_paths B ω hMh hMl hMc hu0_v hv0_v hωu0 hωv0 with
    ⟨_, v1, _, hv1, _, hωv1, _, ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩⟩
  have hv1_x : v1.1 = B.a := by
    have hv1_in : v1.1 = B.a - 1 ∨ v1.1 = B.a := by
      rcases t with ⟨⟨tx, ty⟩, bt⟩
      dsimp only at htx
      cases bt <;> simp only [triVerts, Bool.false_eq_true, ↓reduceIte] at hv1 <;>
        rcases hv1 with rfl | rfl | rfl <;> omega
    rcases hv1_in with h1 | h2
    · exfalso
      have hout : v1 ∉ stripSet B := fun hm => by have := (mem_stripSet.mp hm).1; omega
      have hle : ¬ B.b < v1.1 := by have := B.hab; omega
      have : explorePad B ω v1 = true := by simp [explorePad, hle, hout]
      rw [this] at hωv1; cases hωv1
    · exact h2
  have hPfr_h : Pf.reverse.head? = some v1 := by rwa [List.head?_reverse]
  have hPfr_l : Pf.reverse.getLast? = some v0 := by rwa [List.getLast?_reverse]
  have hPfr_c : Pf.reverse.IsChain adjT := List.isChain_reverse.mpr (hPfc.imp fun _ _ h => adjT_symm h)
  rcases path_first_hit_dropLast (T := fun w => B.b < w.1) hPfr_h hPfr_l (by dsimp [v0]; omega) hPfr_c with
    ⟨Q1, wR, hQ1p, hQ1h, hQ1l, hwRb, hQ1drop, hQ1c⟩
  have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1h
  have hQ1_eq : Q1 = Q1.dropLast ++ [wR] := by
    have hgl := List.dropLast_append_getLast hQ1ne
    have hlast : Q1.getLast hQ1ne = wR := by
      rw [List.getLast?_eq_some_getLast hQ1ne] at hQ1l; exact Option.some.inj hQ1l
    rw [← hlast]; exact hgl.symm
  have hdne : Q1.dropLast ≠ [] := by
    intro hnil; rw [hnil, List.nil_append] at hQ1_eq
    rw [hQ1_eq] at hQ1h; simp at hQ1h; subst hQ1h; have := B.hab; omega
  obtain ⟨wEnd, hwEnd⟩ : ∃ wEnd, Q1.dropLast.getLast? = some wEnd :=
    ⟨Q1.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
  have hadj_end : adjT wEnd wR := by
    rw [hQ1_eq] at hQ1c; exact (List.isChain_append.mp hQ1c).2.2 wEnd hwEnd wR rfl
  have hQ1d_mem : ∀ x ∈ Q1.dropLast, x ∈ stripSet B ∧ ω x = false := fun x hx => by
    have hnotR : ¬ B.b < x.1 := hQ1drop x hx
    have hxPf : x ∈ Pf := List.mem_reverse.mp (hQ1p.subset (List.dropLast_subset _ hx))
    have hωx : explorePad B ω x = false := (hPfm x hxPf).2
    by_cases hxB : x ∈ stripSet B
    · exact ⟨hxB, by simpa [explorePad, hnotR, hxB] using hωx⟩
    · exfalso; simp [explorePad, hnotR, hxB] at hωx
  have hwEnd_b : wEnd.1 = B.b := by
    have hdx := adjT_dx hadj_end
    have hle := (mem_stripSet.mp (hQ1d_mem wEnd (List.mem_of_getLast? hwEnd)).1).2.1
    omega
  have hQ1d_h : Q1.dropLast.head? = some v1 := by
    rw [hQ1_eq, List.head?_append_of_ne_nil _ hdne] at hQ1h; exact hQ1h
  have hQ1d_c : Q1.dropLast.IsChain adjT := by
    rw [hQ1_eq] at hQ1c; exact (List.isChain_append.mp hQ1c).1
  have hLR_false : CrossLR B false ω := ⟨v1, wEnd, hv1_x, hwEnd_b, Q1.dropLast, hQ1d_h, hwEnd, hQ1d_mem, hQ1d_c⟩
  have hLR_t : CrossLR B true (fun u => !(ω u)) := by
    rcases hLR_false with ⟨a, b, ha, hb, P, hp1, hp2, hp3, hp4⟩
    exact ⟨a, b, ha, hb, P, hp1, hp2, fun x hx => ⟨(hp3 x hx).1, by simp [(hp3 x hx).2]⟩, hp4⟩
  have hBT_f : CrossBT B false (fun u => !(ω u)) := by
    rcases hBT with ⟨a, b, ha, hb, P, hp1, hp2, hp3, hp4⟩
    exact ⟨a, b, ha, hb, P, hp1, hp2, fun x hx => ⟨(hp3 x hx).1, by simp [(hp3 x hx).2]⟩, hp4⟩
  exact strip_cross_disjoint B (fun u => !(ω u)) ⟨hLR_t, hBT_f⟩
private def makeBarrier (h : ℤ) (γ : List Z2) : List Z2 :=
  match γ.reverse with
  | [] => []
  | v :: vs =>
    if 2 * v.2 + v.1 = h then γ ++ vs.map (reflV h)
    else γ ++ (v :: vs).map (reflV h)
private lemma makeBarrier_spec {aB bB h : ℤ} (haB : 0 < aB) (hab : aB ≤ bB) (hh : 2 ≤ h)
    {γ : List Z2} {u v : Z2}
    (hu : u.2 = (rectStrip aB bB 0 h hab (by omega)).yBot u.1)
    (hv : v.2 = (rectStrip aB bB 0 h hab (by omega)).yTop v.1)
    (hγh : γ.head? = some u) (hγl : γ.getLast? = some v)
    (hγm : ∀ x ∈ γ, x ∈ stripSet (rectStrip aB bB 0 h hab (by omega)))
    (hγc : γ.IsChain adjT) :
    let S₁ := rectStrip 0 bB 0 (2 * h) (by omega) (by omega)
    let Γ := makeBarrier h γ
    Γ.head? = some u ∧ Γ.getLast? = some (reflV h u) ∧
    u.2 = S₁.yBot u.1 ∧ (reflV h u).2 = S₁.yTop (reflV h u).1 ∧
    (∀ x ∈ Γ, x ∈ stripSet S₁) ∧ Γ.IsChain adjT ∧
    (∀ x : Z2, x ∈ Γ ↔ x ∈ γ ∨ reflV h x ∈ γ) ∧
    (∀ x ∈ Γ, aB ≤ x.1) := by
  intro S₁ Γ
  let B := rectStrip aB bB 0 h hab (by omega)
  have hγne : γ ≠ [] := by intro hn; simp [hn] at hγh
  have hrev_h : γ.reverse.head? = some v := by rwa [List.head?_reverse]
  have hrev_l : γ.reverse.getLast? = some u := by rwa [List.getLast?_reverse]
  have hrev_c : γ.reverse.IsChain adjT := List.isChain_reverse.mpr (hγc.imp fun _ _ h => adjT_symm h)
  cases hreq : γ.reverse with
  | nil => simp [hreq] at hrev_h
  | cons v' vs =>
    rw [hreq] at hrev_h hrev_l hrev_c
    simp only [List.head?_cons, Option.some.injEq] at hrev_h; subst v'
    have hv_top := yTop_rectStrip.mp hv
    have hu_bot := yBot_rectStrip.mp hu
    have hB_sub_S1 : ∀ x ∈ stripSet B, x ∈ stripSet S₁ := fun x hx => by
      rcases mem_rectStrip.mp hx with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by omega, h2, h3, by omega⟩
    have hrefl_S1 : ∀ x ∈ stripSet B, reflV h x ∈ stripSet S₁ := fun x hx => by
      rcases mem_rectStrip.mp hx with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega,
        by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩
    have hmem_vs : ∀ x ∈ vs, x ∈ γ := fun x hx =>
      List.mem_reverse.mp (by rw [hreq]; exact List.mem_cons_of_mem _ hx)
    have hmem_v : v ∈ γ := List.mem_of_getLast? hγl
    have hrefl_v_eq : 2 * v.2 + v.1 = h → reflV h v = v := fun h2v => by
      rcases v with ⟨vx, vy⟩; simp only [reflV, Prod.mk.injEq, true_and]; dsimp only at h2v; omega
    have hrefl_v_adj : 2 * v.2 + v.1 ≠ h → adjT v (reflV h v) := fun hne => by
      refine adjT_of_diff (Or.inr (Or.inl ⟨rfl, ?_⟩))
      dsimp only [reflV]; omega
    have hΓ_def : Γ = if 2 * v.2 + v.1 = h then γ ++ vs.map (reflV h) else γ ++ (v :: vs).map (reflV h) := by
      simp [Γ, makeBarrier, hreq]
    have hmem_iff : ∀ x : Z2, x ∈ Γ ↔ x ∈ γ ∨ reflV h x ∈ γ := by
      intro x
      rw [hΓ_def]
      by_cases h2v : 2 * v.2 + v.1 = h
      · rw [if_pos h2v, List.mem_append, List.mem_map]
        constructor
        · rintro (hx | ⟨y, hy, rfl⟩)
          · exact Or.inl hx
          · right; rw [reflV_invol]; exact hmem_vs y hy
        · rintro (hx | hrx)
          · exact Or.inl hx
          · have hrx' : reflV h x ∈ v :: vs := by rw [← hreq]; exact List.mem_reverse.mpr hrx
            rcases List.mem_cons.mp hrx' with hxv | hxvs
            · left; have : x = v := by rw [← reflV_invol h x, hxv, hrefl_v_eq h2v]
              rwa [this]
            · right; exact ⟨reflV h x, hxvs, reflV_invol h x⟩
      · rw [if_neg h2v, List.mem_append, List.mem_map]
        constructor
        · rintro (hx | ⟨y, hy, rfl⟩)
          · exact Or.inl hx
          · right; rw [reflV_invol]; exact List.mem_reverse.mp (by rw [hreq]; exact hy)
        · rintro (hx | hrx)
          · exact Or.inl hx
          · right; exact ⟨reflV h x, by rw [← hreq]; exact List.mem_reverse.mpr hrx, reflV_invol h x⟩
    refine ⟨?_, ?_, yBot_rectStrip.mpr hu_bot, yTop_rectStrip.mpr ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩,
      ?_, ?_, hmem_iff, ?_⟩
    · rw [hΓ_def]; split_ifs <;> rwa [List.head?_append_of_ne_nil _ hγne]
    · rw [hΓ_def]
      by_cases h2v : 2 * v.2 + v.1 = h
      · rw [if_pos h2v]
        cases vs with
        | nil =>
          simp only [List.map_nil, List.append_nil]
          simp only [List.getLast?_singleton, Option.some.injEq] at hrev_l; subst hrev_l
          rw [hrefl_v_eq h2v]; exact hγl
        | cons z zs =>
          have hne : ((z :: zs).map (reflV h)) ≠ [] := by simp
          rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_map]
          have hzl : (z :: zs).getLast? = some u := by simpa using hrev_l
          rw [hzl]; rfl
      · rw [if_neg h2v]
        have hne : ((v :: vs).map (reflV h)) ≠ [] := by simp
        rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_map, hrev_l]; rfl
    · intro x hx
      rcases (hmem_iff x).mp hx with hxγ | hrxγ
      · exact hB_sub_S1 x (hγm x hxγ)
      · have := hrefl_S1 (reflV h x) (hγm _ hrxγ); rwa [reflV_invol] at this
    · rw [hΓ_def]
      by_cases h2v : 2 * v.2 + v.1 = h
      · rw [if_pos h2v]
        cases vs with
        | nil => simpa using hγc
        | cons z zs =>
          rw [List.isChain_append]
          refine ⟨hγc, List.isChain_map_of_isChain (reflV h) (fun _ _ => adjT_reflV h) (List.isChain_cons_cons.mp hrev_c).2,
            fun a ha b hb => ?_⟩
          rw [hγl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
          have hadj := adjT_reflV h (List.isChain_cons_cons.mp hrev_c).1
          rwa [hrefl_v_eq h2v] at hadj
      · rw [if_neg h2v, List.isChain_append]
        refine ⟨hγc, List.isChain_map_of_isChain (reflV h) (fun _ _ => adjT_reflV h) hrev_c, fun a ha b hb => ?_⟩
        rw [hγl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
        exact hrefl_v_adj h2v
    · intro x hx
      rcases (hmem_iff x).mp hx with hxγ | hrxγ
      · exact (mem_rectStrip.mp (hγm x hxγ)).1
      · have := (mem_rectStrip.mp (hγm _ hrxγ)).1; dsimp [reflV] at this; omega
private noncomputable def leftRegion (S₁ : StripSpec) (Γ : List Z2) : Finset Z2 :=
  (stripSet S₁).filter fun u =>
    u ∉ Γ ∧ ∃ u₀ ∈ stripSet S₁, u₀.1 = S₁.a ∧
      ∃ Q : List Z2, Q.head? = some u₀ ∧ Q.getLast? = some u ∧
        (∀ x ∈ Q, x ∈ stripSet S₁ ∧ x ∉ Γ) ∧ Q.IsChain adjT
private lemma goodExplore_disjoint_leftRegion {aB bB h : ℤ} (haB : 0 < aB) (hab : aB ≤ bB) (hh : 2 ≤ h)
    {ω : Z2 → Bool} {L : List Tri}
    (hG : GoodExplore (rectStrip aB bB 0 h hab (by omega)) ω L)
    {γ : List Z2} {u₀ v₀ : Z2}
    (hu₀ : u₀.2 = (rectStrip aB bB 0 h hab (by omega)).yBot u₀.1)
    (hv₀ : v₀.2 = (rectStrip aB bB 0 h hab (by omega)).yTop v₀.1)
    (hγh : γ.head? = some u₀) (hγl : γ.getLast? = some v₀)
    (hγm : ∀ x ∈ γ, x ∈ stripSet (rectStrip aB bB 0 h hab (by omega)) ∧ ω x = true)
    (hγc : γ.IsChain adjT) :
    Disjoint (triVertsSet L) (leftRegion (rectStrip 0 bB 0 (2 * h) (by omega) (by omega)) (makeBarrier h γ)) := by
  let B := rectStrip aB bB 0 h hab (by omega)
  let S₁ := rectStrip 0 bB 0 (2 * h) (by omega) (by omega)
  let Γ := makeBarrier h γ
  have hΓ := makeBarrier_spec haB hab hh hu₀ hv₀ hγh hγl (fun x hx => (hγm x hx).1) hγc
  rw [Finset.disjoint_left]
  intro u huL huReg
  rcases Finset.mem_filter.mp huReg with ⟨huS1, hu_notΓ, q0, hq0S1, hq0_a, Q, hQh, hQl, hQm, hQc⟩
  rcases mem_triVertsSet.mp huL with ⟨t, htL, hut⟩
  rcases hG with ⟨⟨_, hLh, _, _, hLc⟩, _⟩
  rcases List.append_of_mem htL with ⟨L1, L2, hLeq⟩
  let M := L1 ++ [t]
  have hMh : M.head? = some (exploreTBR B) := by
    cases L1 with
    | nil => simp [M] at hLeq ⊢; rw [hLeq] at hLh; simpa using hLh
    | cons z zs => rw [hLeq] at hLh; simpa [M] using hLh
  have hMl : M.getLast? = some t := by simp [M]
  have hMc : M.IsChain (exploreDualE B ω) := by
    have h1 : L = M ++ L2 := by simp [M, hLeq]
    rw [h1] at hLc; exact (List.isChain_append.mp hLc).1
  let Ymin := B.yBot B.b
  let pu0 : Z2 := (B.b, Ymin - 1)
  let pv0 : Z2 := (B.b + 1, Ymin - 1)
  have hpu0_v : pu0 = (triVerts (exploreTBR B)).1 ∨ pu0 = (triVerts (exploreTBR B)).2.1 ∨
      pu0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inr (by simp [triVerts, exploreTBR, pu0, Ymin]))
  have hpv0_v : pv0 = (triVerts (exploreTBR B)).1 ∨ pv0 = (triVerts (exploreTBR B)).2.1 ∨
      pv0 = (triVerts (exploreTBR B)).2.2 := Or.inr (Or.inl (by simp [triVerts, exploreTBR, pv0, Ymin]))
  have hωpu0 : explorePad B ω pu0 = true := by
    have hout : pu0 ∉ stripSet B := fun hm => by
      have := (mem_stripSet.mp hm).2.2.1; dsimp [pu0, Ymin] at this; omega
    simp [explorePad, pu0, hout]
  have hωpv0 : explorePad B ω pv0 = false := by simp [explorePad, pv0]
  rcases explore_chain_paths B ω hMh hMl hMc hpu0_v hpv0_v hωpu0 hωpv0 with
    ⟨_, v, _, hvt, _, hωv, _, ⟨Pf, hPfh, hPfl, hPfm, hPfc⟩⟩
  have hfalse_in_S1_notΓ : ∀ w : Z2, explorePad B ω w = false → w.1 ≤ bB →
      w ∈ stripSet S₁ ∧ w ∉ Γ := by
    intro w hωw hwle
    have hnotgt : ¬ B.b < w.1 := by dsimp [B, rectStrip]; omega
    have hwB : w ∈ stripSet B := by
      by_contra hout; simp [explorePad, hnotgt, hout] at hωw
    have hωwf : ω w = false := by simpa [explorePad, hnotgt, hwB] using hωw
    have hwB_coords := mem_rectStrip.mp hwB
    have hwS1 : w ∈ stripSet S₁ := mem_rectStrip.mpr ⟨by omega, hwB_coords.2.1, hwB_coords.2.2.1, by omega⟩
    have hw_notΓ : w ∉ Γ := by
      intro hwΓ
      rcases (hΓ.2.2.2.2.2.2.1 w).mp hwΓ with hwγ | hrwγ
      · rw [(hγm w hwγ).2] at hωwf; cases hωwf
      · have hrwB := mem_rectStrip.mp (hγm (reflV h w) hrwγ).1
        dsimp [reflV] at hrwB
        have h2w : 2 * w.2 + w.1 = h := by omega
        have heq_refl : reflV h w = w := by
          rcases w with ⟨wx, wy⟩; simp only [reflV, Prod.mk.injEq, true_and]; dsimp only at h2w; omega
        rw [heq_refl] at hrwγ
        rw [(hγm w hrwγ).2] at hωwf; cases hωwf
    exact ⟨hwS1, hw_notΓ⟩
  have hex_LR_avoid : ∃ P : List Z2, ∃ a b : Z2, a.1 = S₁.a ∧ b.1 = S₁.b ∧
      P.head? = some a ∧ P.getLast? = some b ∧
      (∀ x ∈ P, x ∈ stripSet S₁ ∧ x ∉ Γ) ∧ P.IsChain adjT := by
    by_cases hvgt : bB < v.1
    ·
      have hu_le := (mem_rectStrip.mp huS1).2.1
      have huv_ne : u ≠ v := fun heq => by rw [heq] at hu_le; omega
      have hdx := adjT_dx (tri_verts_adjT t u v hut hvt huv_ne)
      exact ⟨Q, q0, u, hq0_a, by dsimp [S₁, rectStrip]; omega, hQh, hQl, hQm, hQc⟩
    ·
      have hPfr_h : Pf.reverse.head? = some v := by rwa [List.head?_reverse]
      have hPfr_l : Pf.reverse.getLast? = some pv0 := by rwa [List.getLast?_reverse]
      have hPfr_c : Pf.reverse.IsChain adjT := List.isChain_reverse.mpr (hPfc.imp fun _ _ h => adjT_symm h)
      rcases path_first_hit_dropLast (T := fun w => bB < w.1) hPfr_h hPfr_l
          (by dsimp [pv0, B, rectStrip]; omega) hPfr_c with
        ⟨R1, wR, hR1p, hR1h, hR1l, hwRb, hR1drop, hR1c⟩
      have hR1ne : R1 ≠ [] := by intro hn; simp [hn] at hR1h
      have hR1_eq : R1 = R1.dropLast ++ [wR] := by
        have hgl := List.dropLast_append_getLast hR1ne
        have hlast : R1.getLast hR1ne = wR := by
          rw [List.getLast?_eq_some_getLast hR1ne] at hR1l; exact Option.some.inj hR1l
        rw [← hlast]; exact hgl.symm
      have hdne : R1.dropLast ≠ [] := by
        intro hnil; rw [hnil, List.nil_append] at hR1_eq
        rw [hR1_eq] at hR1h; simp at hR1h; subst hR1h; omega
      obtain ⟨wEnd, hwEnd⟩ : ∃ wEnd, R1.dropLast.getLast? = some wEnd :=
        ⟨R1.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
      have hadj_end : adjT wEnd wR := by
        rw [hR1_eq] at hR1c; exact (List.isChain_append.mp hR1c).2.2 wEnd hwEnd wR rfl
      have hR1d_mem : ∀ x ∈ R1.dropLast, x ∈ stripSet S₁ ∧ x ∉ Γ := fun x hx => by
        have hnotgt : ¬ bB < x.1 := hR1drop x hx
        have hxPf : x ∈ Pf := List.mem_reverse.mp (hR1p.subset (List.dropLast_subset _ hx))
        exact hfalse_in_S1_notΓ x (hPfm x hxPf).2 (by omega)
      have hwEnd_b : wEnd.1 = S₁.b := by
        have hdx := adjT_dx hadj_end
        have hle := (mem_rectStrip.mp (hR1d_mem wEnd (List.mem_of_getLast? hwEnd)).1).2.1
        dsimp [S₁, rectStrip]; omega
      have hR1d_h : R1.dropLast.head? = some v := by
        rw [hR1_eq, List.head?_append_of_ne_nil _ hdne] at hR1h; exact hR1h
      have hR1d_c : R1.dropLast.IsChain adjT := by
        rw [hR1_eq] at hR1c; exact (List.isChain_append.mp hR1c).1
      have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
      by_cases huv : u = v
      · cases hRtail : R1.dropLast with
        | nil => contradiction
        | cons v' tail =>
          rw [hRtail] at hR1d_h hwEnd hR1d_c; simp at hR1d_h; subst hR1d_h
          refine ⟨Q ++ tail, q0, wEnd, hq0_a, hwEnd_b, by rwa [List.head?_append_of_ne_nil _ hQne], ?_, ?_, ?_⟩
          · cases tail with
            | nil => simp at hwEnd; subst hwEnd; simpa [huv] using hQl
            | cons z zs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simpa using hwEnd
          · intro x hx; rcases List.mem_append.mp hx with h | h
            · exact hQm x h
            · exact hR1d_mem x (by rw [hRtail]; exact List.mem_cons_of_mem _ h)
          · rw [List.isChain_append]
            refine ⟨hQc, ?_, fun a ha b hb => ?_⟩
            · cases tail with
              | nil => exact List.isChain_nil
              | cons z zs => exact (List.isChain_cons_cons.mp hR1d_c).2
            · rw [hQl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
              cases tail with
              | nil => simp at hb
              | cons z zs =>
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
                rw [huv]; exact (List.isChain_cons_cons.mp hR1d_c).1
      · have hadj_uv : adjT u v := tri_verts_adjT t u v hut hvt huv
        refine ⟨Q ++ R1.dropLast, q0, wEnd, hq0_a, hwEnd_b,
          by rwa [List.head?_append_of_ne_nil _ hQne],
          by rwa [List.getLast?_append_of_ne_nil _ hdne], ?_, ?_⟩
        · intro x hx; rcases List.mem_append.mp hx with h | h
          · exact hQm x h
          · exact hR1d_mem x h
        · rw [List.isChain_append]
          refine ⟨hQc, hR1d_c, fun a ha b hb => ?_⟩
          rw [hQl] at ha; simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
          rw [hR1d_h] at hb; simp only [Option.mem_def, Option.some.injEq] at hb; subst hb
          exact hadj_uv
  rcases hex_LR_avoid with ⟨P, a, b, ha, hb, hPh, hPl, hPm, hPc⟩
  rcases strip_paths_intersect S₁ hPh hPl (fun x hx => (hPm x hx).1) hPc ha hb
      hΓ.1 hΓ.2.1 hΓ.2.2.2.2.1 hΓ.2.2.2.2.2.1 hΓ.2.2.1 hΓ.2.2.2.1 with ⟨z, hzP, hzΓ⟩
  exact (hPm z hzP).2 hzΓ
private lemma leftRegion_hit_ge_quarter {aB bB h : ℤ} (haB : 0 < aB) (hab : aB ≤ bB) (hh : 2 ≤ h)
    (hS1_half : (1 / 2 : ℝ) ≤ P_LR 0 bB 0 (2 * h) (by omega) (by omega))
    {γ : List Z2} {u₀ v₀ : Z2}
    (hu₀ : u₀.2 = (rectStrip aB bB 0 h hab (by omega)).yBot u₀.1)
    (hv₀ : v₀.2 = (rectStrip aB bB 0 h hab (by omega)).yTop v₀.1)
    (hγh : γ.head? = some u₀) (hγl : γ.getLast? = some v₀)
    (hγm : ∀ x ∈ γ, x ∈ stripSet (rectStrip aB bB 0 h hab (by omega)))
    (hγc : γ.IsChain adjT) :
    let S₁ := rectStrip 0 bB 0 (2 * h) (by omega) (by omega)
    let Γ := makeBarrier h γ
    let UL := leftRegion S₁ Γ
    (1 / 4 : ℝ) ≤ probZ2 UL (fun _ => (1 / 2 : ℝ))
      (fun ω => ∃ a ∈ UL, a.1 = 0 ∧ ∃ b ∈ UL, (∃ w ∈ γ, adjT b w) ∧ ConnIn adjT UL ω true a b) := by
  intro S₁ Γ UL
  have hΓ := makeBarrier_spec haB hab hh hu₀ hv₀ hγh hγl hγm hγc
  let E_bot : (Z2 → Bool) → Prop := fun ω =>
    ∃ a ∈ UL, a.1 = 0 ∧ ∃ b ∈ UL, (∃ w ∈ γ, adjT b w) ∧ ConnIn adjT UL ω true a b
  let E_top : (Z2 → Bool) → Prop := fun ω =>
    ∃ a ∈ UL, a.1 = 0 ∧ ∃ b ∈ UL, (∃ w ∈ γ, adjT b (reflV h w)) ∧ ConnIn adjT UL ω true a b
  have hUL_sub_S1 : UL ⊆ stripSet S₁ := Finset.filter_subset _ _
  have hrefl_S1 : ∀ x ∈ stripSet S₁, reflV h x ∈ stripSet S₁ := fun x hx => by
    rcases mem_rectStrip.mp hx with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by dsimp [reflV]; omega, by dsimp [reflV]; omega,
      by dsimp [reflV]; omega, by dsimp [reflV]; omega⟩
  have hrefl_Γ : ∀ x : Z2, reflV h x ∈ Γ ↔ x ∈ Γ := fun x => by
    rw [hΓ.2.2.2.2.2.2.1, hΓ.2.2.2.2.2.2.1, reflV_invol]; exact or_comm
  have hrefl_UL : ∀ x ∈ UL, reflV h x ∈ UL := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hxS1, hxΓ, q0, hq0S1, hq0a, Q, hQh, hQl, hQm, hQc⟩
    refine Finset.mem_filter.mpr ⟨hrefl_S1 x hxS1, fun h => hxΓ ((hrefl_Γ x).mp h),
      reflV h q0, hrefl_S1 q0 hq0S1, by dsimp [reflV]; exact hq0a, Q.map (reflV h),
      by simp [hQh], by simp [hQl], ?_, List.isChain_map_of_isChain (reflV h) (fun _ _ => adjT_reflV h) hQc⟩
    intro y hy; rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact ⟨hrefl_S1 z (hQm z hz).1, fun h => (hQm z hz).2 ((hrefl_Γ z).mp h)⟩
  have hdep_bot : DependsOnZ2 UL E_bot := fun ω₁ ω₂ heq => by
    unfold E_bot
    constructor <;> rintro ⟨a, ha, ha0, b, hb, hw, hc⟩ <;>
      exact ⟨a, ha, ha0, b, hb, hw, by first | exact (connIn_dependsOn UL true a b ω₁ ω₂ heq).mp hc | exact (connIn_dependsOn UL true a b ω₁ ω₂ heq).mpr hc⟩
  have hdep_top : DependsOnZ2 UL E_top := fun ω₁ ω₂ heq => by
    unfold E_top
    constructor <;> rintro ⟨a, ha, ha0, b, hb, hw, hc⟩ <;>
      exact ⟨a, ha, ha0, b, hb, hw, by first | exact (connIn_dependsOn UL true a b ω₁ ω₂ heq).mp hc | exact (connIn_dependsOn UL true a b ω₁ ω₂ heq).mpr hc⟩
  have hdep_or : DependsOnZ2 UL (fun ω => E_bot ω ∨ E_top ω) := fun ω₁ ω₂ heq =>
    or_congr (hdep_bot ω₁ ω₂ heq) (hdep_top ω₁ ω₂ heq)
  have heq_prob : probZ2 UL (fun _ => (1 / 2 : ℝ)) E_bot = probZ2 UL (fun _ => (1 / 2 : ℝ)) E_top := by
    have hmap := probZ2_map (reflV h) (reflV h) (fun x _ => reflV_invol h x) (fun x _ => reflV_invol h x)
      hrefl_UL hrefl_UL (fun _ => (1 / 2 : ℝ)) E_top hdep_top
    rw [← hmap]
    refine probZ2_congr fun ω => ?_
    constructor
    · rintro ⟨a, ha, ha0, b, hb, ⟨w, hwγ, hadj⟩, P, hPh, hPl, hPm, hPc⟩
      refine ⟨reflV h a, hrefl_UL a ha, by dsimp [reflV]; exact ha0,
        reflV h b, hrefl_UL b hb, ⟨w, hwγ, adjT_reflV h hadj⟩, P.map (reflV h),
        by simp [hPh], by simp [hPl], ?_, List.isChain_map_of_isChain (reflV h) (fun _ _ => adjT_reflV h) hPc⟩
      intro y hy; rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact ⟨hrefl_UL z (hPm z hz).1, by dsimp only; rw [reflV_invol]; exact (hPm z hz).2⟩
    · rintro ⟨a, ha, ha0, b, hb, ⟨w, hwγ, hadj⟩, P, hPh, hPl, hPm, hPc⟩
      refine ⟨reflV h a, hrefl_UL a ha, by dsimp [reflV]; exact ha0,
        reflV h b, hrefl_UL b hb, ⟨w, hwγ, by have := adjT_reflV h hadj; rwa [reflV_invol] at this⟩,
        P.map (reflV h), by simp [hPh], by simp [hPl], ?_,
        List.isChain_map_of_isChain (reflV h) (fun _ _ => adjT_reflV h) hPc⟩
      intro y hy; rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact ⟨hrefl_UL z (hPm z hz).1, (hPm z hz).2⟩
  have hLR_imp : ∀ ω : Z2 → Bool, CrossLR S₁ true ω → E_bot ω ∨ E_top ω := by
    intro ω ⟨a, b, ha, hb, P, hPh, hPl, hPm, hPc⟩
    rcases strip_paths_intersect S₁ hPh hPl (fun x hx => (hPm x hx).1) hPc ha hb
        hΓ.1 hΓ.2.1 hΓ.2.2.2.2.1 hΓ.2.2.2.2.2.1 hΓ.2.2.1 hΓ.2.2.2.1 with ⟨z, hzP, hzΓ⟩
    rcases List.append_of_mem hzP with ⟨P1, P2, hPeq⟩
    let Ppre := P1 ++ [z]
    have hPpre_h : Ppre.head? = some a := by
      cases P1 with
      | nil => simp [Ppre] at hPeq ⊢; rw [hPeq] at hPh; simpa using hPh
      | cons x xs => rw [hPeq] at hPh; simpa [Ppre] using hPh
    have hPpre_l : Ppre.getLast? = some z := by simp [Ppre]
    have hPpre_c : Ppre.IsChain adjT := by
      have h1 : P = Ppre ++ P2 := by simp [Ppre, hPeq]
      rw [h1] at hPc; exact (List.isChain_append.mp hPc).1
    rcases path_first_hit_dropLast (T := fun w => w ∈ Γ) hPpre_h hPpre_l hzΓ hPpre_c with
      ⟨Q, w, hQp, hQh, hQl, hwΓ, hQdrop, hQc⟩
    have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
    have hQ_eq : Q = Q.dropLast ++ [w] := by
      have hgl := List.dropLast_append_getLast hQne
      have hlast : Q.getLast hQne = w := by
        rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
      rw [← hlast]; exact hgl.symm
    have hdne : Q.dropLast ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hQ_eq
      rw [hQ_eq] at hQh; simp at hQh; subst hQh
      have hwa := hΓ.2.2.2.2.2.2.2 w hwΓ
      dsimp [S₁, rectStrip] at ha; omega
    obtain ⟨uLast, huLast⟩ : ∃ uLast, Q.dropLast.getLast? = some uLast :=
      ⟨Q.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
    have hadj_last : adjT uLast w := by
      rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).2.2 uLast huLast w rfl
    have hQd_h : Q.dropLast.head? = some a := by
      rw [hQ_eq, List.head?_append_of_ne_nil _ hdne] at hQh; exact hQh
    have hQd_c : Q.dropLast.IsChain adjT := by
      rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).1
    have hQd_sub_P : ∀ x ∈ Q.dropLast, x ∈ P := fun x hx => by
      have hxPpre : x ∈ P1 ++ [z] := hQp.subset (List.dropLast_subset _ hx)
      rw [hPeq]
      rcases List.mem_append.mp hxPpre with h1 | h2
      · exact List.mem_append_left _ h1
      · simp at h2; subst h2; exact List.mem_append_right _ List.mem_cons_self
    have hQd_UL : ∀ x ∈ Q.dropLast, x ∈ UL ∧ ω x = true := by
      intro x hx
      have ⟨hxS1, hωx⟩ := hPm x (hQd_sub_P x hx)
      have hx_notΓ : x ∉ Γ := hQdrop x hx
      rcases List.append_of_mem hx with ⟨R1, R2, hR⟩
      let Rpre := R1 ++ [x]
      have hRpre_h : Rpre.head? = some a := by
        cases R1 with
        | nil => simp [Rpre] at hR ⊢; rw [hR] at hQd_h; simpa using hQd_h
        | cons y ys => rw [hR] at hQd_h; simpa [Rpre] using hQd_h
      have hRpre_c : Rpre.IsChain adjT := by
        have h1 : Q.dropLast = Rpre ++ R2 := by simp [Rpre, hR]
        rw [h1] at hQd_c; exact (List.isChain_append.mp hQd_c).1
      have haS1 : a ∈ stripSet S₁ := (hPm a (hQd_sub_P a (List.mem_of_head? hQd_h))).1
      refine ⟨Finset.mem_filter.mpr ⟨hxS1, hx_notΓ, a, haS1, ha, Rpre, hRpre_h, by simp [Rpre], ?_, hRpre_c⟩, hωx⟩
      intro y hy
      have hyQd : y ∈ Q.dropLast := by
        rw [hR]
        rcases List.mem_append.mp hy with h1 | h2
        · exact List.mem_append_left _ h1
        · simp at h2; subst h2; exact List.mem_append_right _ List.mem_cons_self
      exact ⟨(hPm y (hQd_sub_P y hyQd)).1, hQdrop y hyQd⟩
    have haUL : a ∈ UL := (hQd_UL a (List.mem_of_head? hQd_h)).1
    have huUL : uLast ∈ UL := (hQd_UL uLast (List.mem_of_getLast? huLast)).1
    have hconn : ConnIn adjT UL ω true a uLast := ⟨Q.dropLast, hQd_h, huLast, hQd_UL, hQd_c⟩
    rcases (hΓ.2.2.2.2.2.2.1 w).mp hwΓ with hwγ | hrwγ
    · exact Or.inl ⟨a, haUL, ha, uLast, huUL, ⟨w, hwγ, hadj_last⟩, hconn⟩
    · exact Or.inr ⟨a, haUL, ha, uLast, huUL, ⟨reflV h w, hrwγ, by rwa [reflV_invol]⟩, hconn⟩
  have hor_ge_half : (1 / 2 : ℝ) ≤ probZ2 UL (fun _ => (1 / 2 : ℝ)) (fun ω => E_bot ω ∨ E_top ω) := by
    rw [← probZ2_restrict hUL_sub_S1 _ hdep_or]
    exact le_trans hS1_half (probZ2_mono (fun x _ => half_bounds x) hLR_imp)
  have hinc_bot : Increasing (fun ω : ↥UL → Bool => E_bot (extOf UL ω)) := by
    intro ω₁ ω₂ hle ⟨a, ha, ha0, b, hb, hw, P, h1, h2, h3, h4⟩
    refine ⟨a, ha, ha0, b, hb, hw, P, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, h4⟩
    have hmem := (h3 x hx).1
    rw [extOf_mem _ hmem]
    exact hle ⟨x, hmem⟩ (by have := (h3 x hx).2; rwa [extOf_mem _ hmem] at this)
  have hinc_top : Increasing (fun ω : ↥UL → Bool => E_top (extOf UL ω)) := by
    intro ω₁ ω₂ hle ⟨a, ha, ha0, b, hb, hw, P, h1, h2, h3, h4⟩
    refine ⟨a, ha, ha0, b, hb, hw, P, h1, h2, fun x hx => ⟨(h3 x hx).1, ?_⟩, h4⟩
    have hmem := (h3 x hx).1
    rw [extOf_mem _ hmem]
    exact hle ⟨x, hmem⟩ (by have := (h3 x hx).2; rwa [extOf_mem _ hmem] at this)
  have hsq := prob_sqrt_trick (fun _ : ↥UL => half_bounds (0, 0)) hinc_bot hinc_top heq_prob
  change (1 - probZ2 UL (fun _ => (1 / 2 : ℝ)) E_bot) ^ 2 ≤
      1 - probZ2 UL (fun _ => (1 / 2 : ℝ)) (fun ω => E_bot ω ∨ E_top ω) at hsq
  nlinarith
private lemma P_LR_congr {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ} {hab₁ : a₁ ≤ b₁} {hcd₁ : c₁ + 1 ≤ d₁}
    {hab₂ : a₂ ≤ b₂} {hcd₂ : c₂ + 1 ≤ d₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    P_LR a₁ b₁ c₁ d₁ hab₁ hcd₁ = P_LR a₂ b₂ c₂ d₂ hab₂ hcd₂ := by
  subst ha hb hc hd; rfl
private lemma P_BT_congr {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ} {hab₁ : a₁ ≤ b₁} {hcd₁ : c₁ + 1 ≤ d₁}
    {hab₂ : a₂ ≤ b₂} {hcd₂ : c₂ + 1 ≤ d₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    P_BT a₁ b₁ c₁ d₁ hab₁ hcd₁ = P_BT a₂ b₂ c₂ d₂ hab₂ hcd₂ := by
  subst ha hb hc hd; rfl
private lemma conn_in_chain {V : Finset Z2} {ω : Z2 → Bool} {c : Bool} {L : List Z2}
    (hLm : ∀ x ∈ L, x ∈ V ∧ ω x = c) (hLc : L.IsChain adjT) {x y : Z2} (hx : x ∈ L) (hy : y ∈ L) :
    ConnIn adjT V ω c x y := by
  have hsub : ∀ {p q : Z2} {R : List Z2}, (∀ z ∈ R, z ∈ V ∧ ω z = c) →
      R.IsChain adjT → p ∈ R → q ∈ R → ConnIn adjT V ω c p q ∨ ConnIn adjT V ω c q p := by
    intro p q R hRm hRc hp hq
    induction R with
    | nil => simp at hp
    | cons r rs ihr =>
      rcases List.mem_cons.mp hp with hp_eq | hpr <;> rcases List.mem_cons.mp hq with hq_eq | hqr
      · subst hp_eq; subst hq_eq
        exact Or.inl (connIn_refl (hRm q List.mem_cons_self).1 (hRm q List.mem_cons_self).2)
      · subst hp_eq; left
        rcases List.append_of_mem hqr with ⟨s1, s2, hs⟩
        let P0 := (p :: s1) ++ [q]
        have h1 : p :: rs = P0 ++ s2 := by simp [P0, hs]
        have hgl : P0.getLast? = some q := by
          change ((p :: s1) ++ [q]).getLast? = some q
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        exact ⟨P0, rfl, hgl,
          fun z hz => hRm z (by rw [h1]; exact List.mem_append_left _ hz),
          (List.isChain_append.mp (by rwa [h1] at hRc)).1⟩
      · subst hq_eq; right
        rcases List.append_of_mem hpr with ⟨s1, s2, hs⟩
        let P0 := (q :: s1) ++ [p]
        have h1 : q :: rs = P0 ++ s2 := by simp [P0, hs]
        have hgl : P0.getLast? = some p := by
          change ((q :: s1) ++ [p]).getLast? = some p
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        exact ⟨P0, rfl, hgl,
          fun z hz => hRm z (by rw [h1]; exact List.mem_append_left _ hz),
          (List.isChain_append.mp (by rwa [h1] at hRc)).1⟩
      · have hrc' : rs.IsChain adjT := by
          cases rs with | nil => exact List.isChain_nil | cons _ _ => exact (List.isChain_cons_cons.mp hRc).2
        exact ihr (fun z hz => hRm z (List.mem_cons_of_mem _ hz)) hrc' hpr hqr
  rcases hsub hLm hLc hx hy with h | h
  · exact h
  · exact connIn_symm (fun _ _ => adjT_symm) h
private lemma P_LR_double_ge {m h W : ℕ} (hm : 12 ≤ m) (hm_even : Even m) (hW_even : Even W)
    (hmW : m < W) (hh : 2 ≤ h)
    (hB_LR : (1 / 2 : ℝ) ≤ P_LR 0 (m : ℤ) 0 (h : ℤ) (by omega) (by omega))
    (hB_BT : (1 / 4 : ℝ) ≤ P_BT 0 (m : ℤ) 0 (h : ℤ) (by omega) (by omega))
    (hS1_LR : (1 / 2 : ℝ) ≤ P_LR 0 (W : ℤ) 0 (2 * (h : ℤ)) (by omega) (by omega)) :
    (1 / 512 : ℝ) ≤ P_LR 0 ((2 * W - m : ℕ) : ℤ) 0 (2 * (h : ℤ)) (by omega) (by omega) := by
  let aB : ℤ := (W : ℤ) - (m : ℤ)
  let bB : ℤ := (W : ℤ)
  let bBig : ℤ := ((2 * W - m : ℕ) : ℤ)
  have haB_pos : 0 < aB := by dsimp [aB]; omega
  have habB : aB ≤ bB := by dsimp [aB, bB]; omega
  have h2W : bBig = 2 * (W : ℤ) - (m : ℤ) := by dsimp [bBig]; omega
  let B := rectStrip aB bB 0 (h : ℤ) habB (by omega)
  let S₁ := rectStrip 0 bB 0 (2 * (h : ℤ)) (by omega) (by omega)
  let S₂ := rectStrip aB bBig 0 (2 * (h : ℤ)) (by omega) (by omega)
  let Sbig := rectStrip 0 bBig 0 (2 * (h : ℤ)) (by omega) (by omega)
  have hB_sub_S1 : stripSet B ⊆ stripSet S₁ := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by omega, h2, h3, by omega⟩
  have hS1_sub_big : stripSet S₁ ⊆ stripSet Sbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨h1, by omega, h3, h4⟩
  have hS2_sub_big : stripSet S₂ ⊆ stripSet Sbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    exact mem_rectStrip.mpr ⟨by omega, h2, h3, h4⟩
  have hB_sub_big : stripSet B ⊆ stripSet Sbig := Finset.Subset.trans hB_sub_S1 hS1_sub_big
  rcases hm_even with ⟨km, rfl⟩; rcases hW_even with ⟨kW, rfl⟩
  have hP_B_LR : (1 / 2 : ℝ) ≤ probZ2 (stripSet B) (fun _ => (1 / 2 : ℝ)) (CrossLR B true) := by
    have hsh := P_LR_shiftH ((kW : ℤ) - (km : ℤ)) (a := 0) (b := ((km + km : ℕ) : ℤ)) (c := 0) (d := (h : ℤ))
      (by omega) (by omega)
    have hBeq : B = rectStrip (0 + 2 * ((kW : ℤ) - (km : ℤ))) (((km + km : ℕ) : ℤ) + 2 * ((kW : ℤ) - (km : ℤ))) 0 (h : ℤ)
        (by omega) (by omega) :=
      rectStrip_eq (by dsimp [aB]; omega) (by dsimp [bB]; omega) rfl rfl
    have heq : probZ2 (stripSet B) (fun _ => (1 / 2 : ℝ)) (CrossLR B true) =
        P_LR 0 ((km + km : ℕ) : ℤ) 0 (h : ℤ) (by omega) (by omega) := by
      rw [← hsh, hBeq]; rfl
    linarith
  have hP_B_BT : (1 / 4 : ℝ) ≤ probZ2 (stripSet B) (fun _ => (1 / 2 : ℝ)) (CrossBT B true) := by
    have hsh := P_BT_shiftH ((kW : ℤ) - (km : ℤ)) (a := 0) (b := ((km + km : ℕ) : ℤ)) (c := 0) (d := (h : ℤ))
      (by omega) (by omega)
    have hBeq : B = rectStrip (0 + 2 * ((kW : ℤ) - (km : ℤ))) (((km + km : ℕ) : ℤ) + 2 * ((kW : ℤ) - (km : ℤ))) 0 (h : ℤ)
        (by omega) (by omega) :=
      rectStrip_eq (by dsimp [aB]; omega) (by dsimp [bB]; omega) rfl rfl
    have heq : probZ2 (stripSet B) (fun _ => (1 / 2 : ℝ)) (CrossBT B true) =
        P_BT 0 ((km + km : ℕ) : ℤ) 0 (h : ℤ) (by omega) (by omega) := by
      rw [← hsh, hBeq]; rfl
    linarith
  let A₁ : (Z2 → Bool) → Prop := fun ω =>
    ∃ γ : List Z2, (∃ u v : Z2, u.2 = B.yBot u.1 ∧ v.2 = B.yTop v.1 ∧
        γ.head? = some u ∧ γ.getLast? = some v ∧
        (∀ x ∈ γ, x ∈ stripSet B ∧ ω x = true) ∧ γ.IsChain adjT) ∧
      (∃ a ∈ stripSet S₁, a.1 = 0 ∧ ∃ b ∈ γ, ConnIn adjT (stripSet S₁) ω true a b)
  let A₂ : (Z2 → Bool) → Prop := fun ω =>
    ∃ γ : List Z2, (∃ u v : Z2, u.2 = B.yBot u.1 ∧ v.2 = B.yTop v.1 ∧
        γ.head? = some u ∧ γ.getLast? = some v ∧
        (∀ x ∈ γ, x ∈ stripSet B ∧ ω x = true) ∧ γ.IsChain adjT) ∧
      (∃ a ∈ stripSet S₂, a.1 = bBig ∧ ∃ b ∈ γ, ConnIn adjT (stripSet S₂) ω true a b)
  have hA1_dep : DependsOnZ2 (stripSet S₁) A₁ := by
    intro ω₁ ω₂ heq
    have hdir : ∀ σ₁ σ₂ : Z2 → Bool, (∀ x ∈ stripSet S₁, σ₁ x = σ₂ x) → A₁ σ₁ → A₁ σ₂ := by
      intro σ₁ σ₂ h ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, hc⟩⟩
      exact ⟨γ, ⟨u, v, hu, hv, h1, h2, fun x hx => ⟨(h3 x hx).1, by rw [← h x (hB_sub_S1 (h3 x hx).1)]; exact (h3 x hx).2⟩, h4⟩,
        ⟨a, ha, ha0, b, hb, (connIn_dependsOn (stripSet S₁) true a b σ₁ σ₂ h).mp hc⟩⟩
    exact ⟨hdir ω₁ ω₂ heq, hdir ω₂ ω₁ (fun x hx => (heq x hx).symm)⟩
  have hA2_dep : DependsOnZ2 (stripSet S₂) A₂ := by
    have hB_sub_S2 : stripSet B ⊆ stripSet S₂ := fun u hu => by
      rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨h1, by omega, h3, by omega⟩
    intro ω₁ ω₂ heq
    have hdir : ∀ σ₁ σ₂ : Z2 → Bool, (∀ x ∈ stripSet S₂, σ₁ x = σ₂ x) → A₂ σ₁ → A₂ σ₂ := by
      intro σ₁ σ₂ h ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, hc⟩⟩
      exact ⟨γ, ⟨u, v, hu, hv, h1, h2, fun x hx => ⟨(h3 x hx).1, by rw [← h x (hB_sub_S2 (h3 x hx).1)]; exact (h3 x hx).2⟩, h4⟩,
        ⟨a, ha, ha0, b, hb, (connIn_dependsOn (stripSet S₂) true a b σ₁ σ₂ h).mp hc⟩⟩
    exact ⟨hdir ω₁ ω₂ heq, hdir ω₂ ω₁ (fun x hx => (heq x hx).symm)⟩
  have hA1_inc : IncreasingZ2 A₁ := by
    intro ω₁ ω₂ hle ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, P, hp1, hp2, hp3, hp4⟩⟩
    exact ⟨γ, ⟨u, v, hu, hv, h1, h2, fun x hx => ⟨(h3 x hx).1, hle x (h3 x hx).2⟩, h4⟩,
      ⟨a, ha, ha0, b, hb, P, hp1, hp2, fun x hx => ⟨(hp3 x hx).1, hle x (hp3 x hx).2⟩, hp4⟩⟩
  have hA2_inc : IncreasingZ2 A₂ := by
    intro ω₁ ω₂ hle ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, P, hp1, hp2, hp3, hp4⟩⟩
    exact ⟨γ, ⟨u, v, hu, hv, h1, h2, fun x hx => ⟨(h3 x hx).1, hle x (h3 x hx).2⟩, h4⟩,
      ⟨a, ha, ha0, b, hb, P, hp1, hp2, fun x hx => ⟨(hp3 x hx).1, hle x (hp3 x hx).2⟩, hp4⟩⟩
  have hP_A1 : (1 / 16 : ℝ) ≤ probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) A₁ := by
    let explFn : (Z2 → Bool) → List Tri := fun ω => Classical.choose (explore_exists B ω)
    have hexpl_spec : ∀ ω, IsExplorePath B ω (explFn ω) := fun ω => Classical.choose_spec (explore_exists B ω)
    let allPaths : Finset (List Tri) :=
      (Finset.univ : Finset (↥(stripSet B) → Bool)).image (fun ω => explFn (extOf (stripSet B) ω))
    let goodPaths : Finset (List Tri) := allPaths.filter (fun L => ∀ t ∈ L, B.a ≤ t.1.1)
    have hexpl_in : ∀ ω : Z2 → Bool, GoodExplore B ω (explFn ω) → explFn ω ∈ goodPaths := by
      intro ω hG
      refine Finset.mem_filter.mpr ⟨?_, hG.2⟩
      refine Finset.mem_image.mpr ⟨fun x => ω x.val, Finset.mem_univ _, ?_⟩
      have heq_B : ∀ u ∈ triVertsSet (explFn ω) ∩ stripSet B, extOf (stripSet B) (fun x => ω x.val) u = ω u := by
        intro u hu; rw [extOf_mem _ (Finset.mem_inter.mp hu).2]
      have hIs2 := (isExplorePath_dependsOn B (explFn ω) _ _ heq_B).mpr hG.1
      exact explore_unique B _ (hexpl_spec _) hIs2
    have hper_L : ∀ L ∈ goodPaths,
        (1 / 4 : ℝ) * probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => GoodExplore B ω L) ≤
        probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => GoodExplore B ω L ∧ A₁ ω) := by
      intro L hL
      let VL : Finset Z2 := triVertsSet L ∩ stripSet S₁
      have hVL_sub : VL ⊆ stripSet S₁ := Finset.inter_subset_right
      have hG_dep : DependsOnZ2 VL (fun ω => GoodExplore B ω L) := by
        intro ω₁ ω₂ heq
        have heqB : ∀ u ∈ triVertsSet L ∩ stripSet B, ω₁ u = ω₂ u := fun u hu =>
          heq u (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hB_sub_S1 (Finset.mem_inter.mp hu).2⟩)
        exact and_congr (isExplorePath_dependsOn B L ω₁ ω₂ heqB) Iff.rfl
      rw [probZ2_restrict hVL_sub _ hG_dep]
      refine probZ2_cond_lower hVL_sub (fun _ => (1 / 2 : ℝ)) (fun x _ => half_bounds x)
        hG_dep hA1_dep (1 / 4) ?_
      intro ω₁ hG1
      rcases goodExplore_extract_BT B ω₁ hG1 with ⟨γ, u₀, v₀, hu₀, hv₀, hγh, hγl, hγm, hγc⟩
      let Γ := makeBarrier (h : ℤ) γ
      let UL := leftRegion S₁ Γ
      have hdisj := goodExplore_disjoint_leftRegion haB_pos habB (by omega) hG1 hu₀ hv₀ hγh hγl
        (fun x hx => ⟨(hγm x hx).2.1, (hγm x hx).2.2⟩) hγc
      have hUL_sub_diff : UL ⊆ stripSet S₁ \ VL := fun x hx => by
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, fun hxVL => ?_⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hxVL).1 hx
      let Ehit : (Z2 → Bool) → Prop := fun ω₂ =>
        ∃ a ∈ UL, a.1 = 0 ∧ ∃ b ∈ UL, (∃ w ∈ γ, adjT b w) ∧ ConnIn adjT UL ω₂ true a b
      have hEhit_dep : DependsOnZ2 UL Ehit := fun σ₁ σ₂ heq => by
        unfold Ehit
        constructor <;> rintro ⟨a, ha, ha0, b, hb, hw, hc⟩ <;>
          exact ⟨a, ha, ha0, b, hb, hw, by first | exact (connIn_dependsOn UL true a b σ₁ σ₂ heq).mp hc | exact (connIn_dependsOn UL true a b σ₁ σ₂ heq).mpr hc⟩
      have hEhit_ge : (1 / 4 : ℝ) ≤ probZ2 UL (fun _ => (1 / 2 : ℝ)) Ehit :=
        leftRegion_hit_ge_quarter haB_pos habB (by omega) hS1_LR hu₀ hv₀ hγh hγl
          (fun x hx => (hγm x hx).2.1) hγc
      rw [← probZ2_restrict hUL_sub_diff _ hEhit_dep] at hEhit_ge
      refine le_trans hEhit_ge (probZ2_mono (fun x _ => half_bounds x) fun ω₂ hhit => ?_)
      let ωcomb : Z2 → Bool := fun x => if x ∈ VL then ω₁ x else ω₂ x
      rcases hhit with ⟨a, haUL, ha0, b, hbUL, ⟨w, hwγ, hadj_bw⟩, P, hPh, hPl, hPm, hPc⟩
      have hPne : P ≠ [] := by intro hn; simp [hn] at hPh
      have hγ_comb : ∀ x ∈ γ, x ∈ stripSet B ∧ ωcomb x = true := fun x hx => by
        have ⟨hxL, hxB, hωx⟩ := hγm x hx
        have hxVL : x ∈ VL := Finset.mem_inter.mpr ⟨hxL, hB_sub_S1 hxB⟩
        exact ⟨hxB, by simp [ωcomb, hxVL, hωx]⟩
      refine ⟨γ, ⟨u₀, v₀, hu₀, hv₀, hγh, hγl, hγ_comb, hγc⟩,
        ⟨a, (Finset.mem_filter.mp haUL).1, ha0, w, hwγ, P ++ [w],
          by rwa [List.head?_append_of_ne_nil _ hPne], by simp, ?_, ?_⟩⟩
      · intro x hx; rcases List.mem_append.mp hx with hxP | hx'
        · have ⟨hxUL, hω2x⟩ := hPm x hxP
          have hx_notVL : x ∉ VL := (Finset.mem_sdiff.mp (hUL_sub_diff hxUL)).2
          exact ⟨(Finset.mem_filter.mp hxUL).1, by simp [hx_notVL, hω2x]⟩
        · simp at hx'; subst x
          exact ⟨hB_sub_S1 (hγ_comb w hwγ).1, (hγ_comb w hwγ).2⟩
      · rw [List.isChain_append]
        refine ⟨hPc, List.isChain_singleton w, fun x hx y hy => ?_⟩
        rw [hPl] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact hadj_bw
    have hdisj_G : ∀ L₁ ∈ goodPaths, ∀ L₂ ∈ goodPaths, L₁ ≠ L₂ →
        ∀ ω : ↥(stripSet S₁) → Bool, ¬ (GoodExplore B (extOf (stripSet S₁) ω) L₁ ∧
          GoodExplore B (extOf (stripSet S₁) ω) L₂) := fun L₁ _ L₂ _ hne ω ⟨h1, h2⟩ =>
      hne (explore_unique B _ h1.1 h2.1)
    have hdisj_GA : ∀ L₁ ∈ goodPaths, ∀ L₂ ∈ goodPaths, L₁ ≠ L₂ →
        ∀ ω : ↥(stripSet S₁) → Bool, ¬ ((GoodExplore B (extOf (stripSet S₁) ω) L₁ ∧ A₁ (extOf (stripSet S₁) ω)) ∧
          (GoodExplore B (extOf (stripSet S₁) ω) L₂ ∧ A₁ (extOf (stripSet S₁) ω))) :=
      fun L₁ h1 L₂ h2 hne ω ⟨hA, hB⟩ => hdisj_G L₁ h1 L₂ h2 hne ω ⟨hA.1, hB.1⟩
    have hunion_BT : ∀ ω : ↥(stripSet S₁) → Bool,
        CrossBT B true (extOf (stripSet S₁) ω) ↔ ∃ L ∈ goodPaths, GoodExplore B (extOf (stripSet S₁) ω) L := by
      intro ω
      constructor
      · intro hBT
        have hG := crossBT_implies_goodExplore B _ (hexpl_spec (extOf (stripSet S₁) ω)) hBT
        exact ⟨explFn (extOf (stripSet S₁) ω), hexpl_in _ hG, hG⟩
      · rintro ⟨L, _, hG⟩
        rcases goodExplore_extract_BT B _ hG with ⟨γ, u, v, hu, hv, h1, h2, h3, h4⟩
        exact ⟨u, v, hu, hv, γ, h1, h2, fun x hx => ⟨(h3 x hx).2.1, (h3 x hx).2.2⟩, h4⟩
    have hsum_G : probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (CrossBT B true) =
        ∑ L ∈ goodPaths, probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => GoodExplore B ω L) := by
      unfold probZ2
      rw [prob_congr hunion_BT]
      exact prob_exists_finset_eq_sum goodPaths _ (fun L ω => GoodExplore B (extOf (stripSet S₁) ω) L) hdisj_G
    have hsum_GA : probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => ∃ L ∈ goodPaths, GoodExplore B ω L ∧ A₁ ω) =
        ∑ L ∈ goodPaths, probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => GoodExplore B ω L ∧ A₁ ω) := by
      unfold probZ2
      exact prob_exists_finset_eq_sum goodPaths _
        (fun L ω => GoodExplore B (extOf (stripSet S₁) ω) L ∧ A₁ (extOf (stripSet S₁) ω)) hdisj_GA
    have hBT_S1 : (1 / 4 : ℝ) ≤ probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (CrossBT B true) := by
      rw [probZ2_restrict hB_sub_S1 _ (crossBT_dependsOn B true)]; exact hP_B_BT
    have hle1 : (1 / 4 : ℝ) * probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (CrossBT B true) ≤
        probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => ∃ L ∈ goodPaths, GoodExplore B ω L ∧ A₁ ω) := by
      rw [hsum_G, hsum_GA, Finset.mul_sum]
      exact Finset.sum_le_sum fun L hL => hper_L L hL
    have hle2 : probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) (fun ω => ∃ L ∈ goodPaths, GoodExplore B ω L ∧ A₁ ω) ≤
        probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) A₁ :=
      probZ2_mono (fun x _ => half_bounds x) (fun _ ⟨_, _, _, hA⟩ => hA)
    linarith
  let M_refl : ℤ := 2 * (kW : ℤ) - (km : ℤ)
  have hP_A2 : (1 / 16 : ℝ) ≤ probZ2 (stripSet S₂) (fun _ => (1 / 2 : ℝ)) A₂ := by
    have hS1_to_S2 : ∀ u ∈ stripSet S₁, reflH M_refl u ∈ stripSet S₂ := fun u hu => by
      rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by dsimp [reflH, M_refl, aB]; omega, by dsimp [reflH, M_refl, bBig]; omega,
        by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩
    have hS2_to_S1 : ∀ u ∈ stripSet S₂, reflH M_refl u ∈ stripSet S₁ := fun u hu => by
      rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by dsimp [reflH, M_refl, bBig]; omega, by dsimp [reflH, M_refl, aB, bB]; omega,
        by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩
    have hB_to_B : ∀ u ∈ stripSet B, reflH M_refl u ∈ stripSet B := fun u hu => by
      rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by dsimp [reflH, M_refl, aB, bB]; omega, by dsimp [reflH, M_refl, aB, bB]; omega,
        by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩
    have hmap := probZ2_map (reflH M_refl) (reflH M_refl)
      (fun u _ => reflH_invol M_refl u) (fun u _ => reflH_invol M_refl u)
      hS1_to_S2 hS2_to_S1 (fun _ => (1 / 2 : ℝ)) A₂ hA2_dep
    have heq : probZ2 (stripSet S₁) (fun _ => (1 / 2 : ℝ)) A₁ =
        probZ2 (stripSet S₂) (fun _ => (1 / 2 : ℝ)) A₂ := by
      rw [← hmap]
      refine probZ2_congr fun ω => ?_
      constructor
      · rintro ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, P, hp1, hp2, hp3, hp4⟩⟩
        have hu' := yBot_rectStrip.mp hu; have hv' := yTop_rectStrip.mp hv
        refine ⟨γ.map (reflH M_refl),
          ⟨reflH M_refl u, reflH M_refl v,
            yBot_rectStrip.mpr ⟨by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩,
            yTop_rectStrip.mpr ⟨by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩,
            by simp [h1], by simp [h2], ?_, List.isChain_map_of_isChain (reflH M_refl) (fun _ _ => adjT_reflH M_refl) h4⟩,
          ⟨reflH M_refl a, hS1_to_S2 a ha, by dsimp [reflH, M_refl, bBig]; omega,
            reflH M_refl b, List.mem_map_of_mem hb, P.map (reflH M_refl),
            by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (reflH M_refl) (fun _ _ => adjT_reflH M_refl) hp4⟩⟩
        · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact ⟨hB_to_B x (h3 x hx).1, by dsimp only; rw [reflH_invol]; exact (h3 x hx).2⟩
        · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact ⟨hS1_to_S2 x (hp3 x hx).1, by dsimp only; rw [reflH_invol]; exact (hp3 x hx).2⟩
      · rintro ⟨γ, ⟨u, v, hu, hv, h1, h2, h3, h4⟩, ⟨a, ha, ha0, b, hb, P, hp1, hp2, hp3, hp4⟩⟩
        have hu' := yBot_rectStrip.mp hu; have hv' := yTop_rectStrip.mp hv
        refine ⟨γ.map (reflH M_refl),
          ⟨reflH M_refl u, reflH M_refl v,
            yBot_rectStrip.mpr ⟨by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩,
            yTop_rectStrip.mpr ⟨by dsimp [reflH, M_refl]; omega, by dsimp [reflH, M_refl]; omega⟩,
            by simp [h1], by simp [h2], ?_, List.isChain_map_of_isChain (reflH M_refl) (fun _ _ => adjT_reflH M_refl) h4⟩,
          ⟨reflH M_refl a, hS2_to_S1 a ha, by dsimp [reflH, M_refl, bBig] at ha0 ⊢; omega,
            reflH M_refl b, List.mem_map_of_mem hb, P.map (reflH M_refl),
            by simp [hp1], by simp [hp2], ?_, List.isChain_map_of_isChain (reflH M_refl) (fun _ _ => adjT_reflH M_refl) hp4⟩⟩
        · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact ⟨hB_to_B x (h3 x hx).1, (h3 x hx).2⟩
        · intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact ⟨hS2_to_S1 x (hp3 x hx).1, (hp3 x hx).2⟩
    linarith
  have himp_LR : ∀ ω, (A₁ ω ∧ A₂ ω) ∧ CrossLR B true ω → CrossLR Sbig true ω := by
    intro ω ⟨⟨⟨γ₁, ⟨u₁, v₁, hu₁, hv₁, hγ1h, hγ1l, hγ1m, hγ1c⟩, ⟨a₁, ha1, ha1_0, b₁, hb1, hc1⟩⟩,
             ⟨γ₂, ⟨u₂, v₂, hu₂, hv₂, hγ2h, hγ2l, hγ2m, hγ2c⟩, ⟨a₂, ha2, ha2_b, b₂, hb2, hc2⟩⟩⟩,
            ⟨pL, pR, hpL, hpR, PB, hPBh, hPBl, hPBm, hPBc⟩⟩
    rcases strip_paths_intersect B hPBh hPBl (fun x hx => (hPBm x hx).1) hPBc hpL hpR
        hγ1h hγ1l (fun x hx => (hγ1m x hx).1) hγ1c hu₁ hv₁ with ⟨z₁, hz1PB, hz1γ1⟩
    rcases strip_paths_intersect B hPBh hPBl (fun x hx => (hPBm x hx).1) hPBc hpL hpR
        hγ2h hγ2l (fun x hx => (hγ2m x hx).1) hγ2c hu₂ hv₂ with ⟨z₂, hz2PB, hz2γ2⟩
    have hlift_conn : ∀ {V : Finset Z2} (hsub : V ⊆ stripSet Sbig) {x y : Z2},
        ConnIn adjT V ω true x y → ConnIn adjT (stripSet Sbig) ω true x y :=
      fun {V} hsub {x y} ⟨P, h1, h2, h3, h4⟩ => ⟨P, h1, h2, fun z hz => ⟨hsub (h3 z hz).1, (h3 z hz).2⟩, h4⟩
    have hc_a1_b1 : ConnIn adjT (stripSet Sbig) ω true a₁ b₁ := hlift_conn hS1_sub_big hc1
    have hc_b1_z1 : ConnIn adjT (stripSet Sbig) ω true b₁ z₁ :=
      conn_in_chain (fun x hx => ⟨hB_sub_big (hγ1m x hx).1, (hγ1m x hx).2⟩) hγ1c hb1 hz1γ1
    have hc_z1_z2 : ConnIn adjT (stripSet Sbig) ω true z₁ z₂ :=
      conn_in_chain (fun x hx => ⟨hB_sub_big (hPBm x hx).1, (hPBm x hx).2⟩) hPBc hz1PB hz2PB
    have hc_z2_b2 : ConnIn adjT (stripSet Sbig) ω true z₂ b₂ :=
      conn_in_chain (fun x hx => ⟨hB_sub_big (hγ2m x hx).1, (hγ2m x hx).2⟩) hγ2c hz2γ2 hb2
    have hc_b2_a2 : ConnIn adjT (stripSet Sbig) ω true b₂ a₂ :=
      connIn_symm (fun _ _ => adjT_symm) (hlift_conn hS2_sub_big hc2)
    rcases connIn_trans hc_a1_b1 (connIn_trans hc_b1_z1 (connIn_trans hc_z1_z2 (connIn_trans hc_z2_b2 hc_b2_a2))) with
      ⟨Ptot, h1, h2, h3, h4⟩
    exact ⟨a₁, a₂, ha1_0, ha2_b, Ptot, h1, h2, h3, h4⟩
  have hfkg1 := probZ2_fkg (W := stripSet Sbig) (fun x _ => half_bounds x) hA1_inc hA2_inc
  have hA12_inc : IncreasingZ2 (fun ω => A₁ ω ∧ A₂ ω) := fun _ _ hle ⟨h1, h2⟩ => ⟨hA1_inc _ _ hle h1, hA2_inc _ _ hle h2⟩
  have hfkg2 := probZ2_fkg (W := stripSet Sbig) (fun x _ => half_bounds x) hA12_inc (crossLR_increasing B)
  have h1_big : (1 / 16 : ℝ) ≤ probZ2 (stripSet Sbig) (fun _ => (1 / 2 : ℝ)) A₁ := by
    rw [probZ2_restrict hS1_sub_big _ hA1_dep]; exact hP_A1
  have h2_big : (1 / 16 : ℝ) ≤ probZ2 (stripSet Sbig) (fun _ => (1 / 2 : ℝ)) A₂ := by
    rw [probZ2_restrict hS2_sub_big _ hA2_dep]; exact hP_A2
  have hB_big : (1 / 2 : ℝ) ≤ probZ2 (stripSet Sbig) (fun _ => (1 / 2 : ℝ)) (CrossLR B true) := by
    rw [probZ2_restrict hB_sub_big _ (crossLR_dependsOn B true)]; exact hP_B_LR
  have h12 : (1 / 256 : ℝ) ≤ probZ2 (stripSet Sbig) (fun _ => (1 / 2 : ℝ)) (fun ω => A₁ ω ∧ A₂ ω) := by nlinarith
  have hprod : (1 / 512 : ℝ) ≤ probZ2 (stripSet Sbig) (fun _ => (1 / 2 : ℝ))
      (fun ω => (A₁ ω ∧ A₂ ω) ∧ CrossLR B true ω) := by nlinarith
  exact le_trans hprod (probZ2_mono (fun x _ => half_bounds x) himp_LR)
private lemma P_LR_glue {a₁ a₂ b₁ b₂ c d : ℤ}
    (ha : a₁ ≤ a₂) (hmid : a₂ ≤ b₁) (hb : b₁ ≤ b₂) (hcd : c + 1 ≤ d) :
    P_LR a₁ b₁ c d (le_trans ha hmid) hcd *
    P_BT a₂ b₁ c d hmid hcd *
    P_LR a₂ b₂ c d (le_trans hmid hb) hcd ≤
    P_LR a₁ b₂ c d (le_trans (le_trans ha hmid) hb) hcd := by
  let R1 := rectStrip a₁ b₁ c d (le_trans ha hmid) hcd
  let Rov := rectStrip a₂ b₁ c d hmid hcd
  let R2 := rectStrip a₂ b₂ c d (le_trans hmid hb) hcd
  let Rbig := rectStrip a₁ b₂ c d (le_trans (le_trans ha hmid) hb) hcd
  have h1_sub : stripSet R1 ⊆ stripSet Rbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩; exact mem_rectStrip.mpr ⟨h1, by omega, h3, h4⟩
  have hov_sub : stripSet Rov ⊆ stripSet Rbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩; exact mem_rectStrip.mpr ⟨by omega, by omega, h3, h4⟩
  have h2_sub : stripSet R2 ⊆ stripSet Rbig := fun u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩; exact mem_rectStrip.mpr ⟨by omega, h2, h3, h4⟩
  have himp : ∀ ω, (CrossLR R1 true ω ∧ CrossBT Rov true ω) ∧ CrossLR R2 true ω → CrossLR Rbig true ω := by
    intro ω ⟨⟨⟨u1L, u1R, hu1L, hu1R, P1, hP1h, hP1l, hP1m, hP1c⟩,
              ⟨vB, vT, hvB, hvT, Q, hQh, hQl, hQm, hQc⟩⟩,
             ⟨u2L, u2R, hu2L, hu2R, P2, hP2h, hP2l, hP2m, hP2c⟩⟩
    have hQm_R1 : ∀ x ∈ Q, x ∈ stripSet R1 := fun x hx => by
      rcases mem_rectStrip.mp (hQm x hx).1 with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨by omega, h2, h3, h4⟩
    have hQm_R2 : ∀ x ∈ Q, x ∈ stripSet R2 := fun x hx => by
      rcases mem_rectStrip.mp (hQm x hx).1 with ⟨h1, h2, h3, h4⟩
      exact mem_rectStrip.mpr ⟨h1, by omega, h3, h4⟩
    rcases strip_paths_intersect R1 hP1h hP1l (fun x hx => (hP1m x hx).1) hP1c hu1L hu1R
        hQh hQl hQm_R1 hQc hvB hvT with ⟨z₁, hz1P1, hz1Q⟩
    rcases strip_paths_intersect R2 hP2h hP2l (fun x hx => (hP2m x hx).1) hP2c hu2L hu2R
        hQh hQl hQm_R2 hQc hvB hvT with ⟨z₂, hz2P2, hz2Q⟩
    have hc1 := conn_in_chain (fun x hx => ⟨h1_sub (hP1m x hx).1, (hP1m x hx).2⟩) hP1c (List.mem_of_head? hP1h) hz1P1
    have hcq := conn_in_chain (fun x hx => ⟨hov_sub (hQm x hx).1, (hQm x hx).2⟩) hQc hz1Q hz2Q
    have hc2 := conn_in_chain (fun x hx => ⟨h2_sub (hP2m x hx).1, (hP2m x hx).2⟩) hP2c hz2P2 (List.mem_of_getLast? hP2l)
    rcases connIn_trans hc1 (connIn_trans hcq hc2) with ⟨Ptot, h1, h2, h3, h4⟩
    exact ⟨u1L, u2R, hu1L, hu2R, Ptot, h1, h2, h3, h4⟩
  have hfkg1 := probZ2_fkg (W := stripSet Rbig) (fun x _ => half_bounds x) (crossLR_increasing R1) (crossBT_increasing Rov)
  have h1ov_inc : IncreasingZ2 (fun ω => CrossLR R1 true ω ∧ CrossBT Rov true ω) :=
    fun _ _ hle ⟨h1, h2⟩ => ⟨crossLR_increasing R1 _ _ hle h1, crossBT_increasing Rov _ _ hle h2⟩
  have hfkg2 := probZ2_fkg (W := stripSet Rbig) (fun x _ => half_bounds x) h1ov_inc (crossLR_increasing R2)
  have hR1_eq : probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossLR R1 true) = P_LR a₁ b₁ c d (le_trans ha hmid) hcd :=
    probZ2_restrict h1_sub _ (crossLR_dependsOn R1 true)
  have hRov_eq : probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossBT Rov true) = P_BT a₂ b₁ c d hmid hcd :=
    probZ2_restrict hov_sub _ (crossBT_dependsOn Rov true)
  have hR2_eq : probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (CrossLR R2 true) = P_LR a₂ b₂ c d (le_trans hmid hb) hcd :=
    probZ2_restrict h2_sub _ (crossLR_dependsOn R2 true)
  have hnn2 : 0 ≤ P_LR a₂ b₂ c d (le_trans hmid hb) hcd := prob_nonneg (fun x => half_bounds x.val) _
  rw [hR1_eq, hRov_eq] at hfkg1
  rw [hR2_eq] at hfkg2
  have hstep : P_LR a₁ b₁ c d (le_trans ha hmid) hcd * P_BT a₂ b₁ c d hmid hcd *
      P_LR a₂ b₂ c d (le_trans hmid hb) hcd ≤
      probZ2 (stripSet Rbig) (fun _ => (1 / 2 : ℝ)) (fun ω => (CrossLR R1 true ω ∧ CrossBT Rov true ω) ∧ CrossLR R2 true ω) :=
    le_trans (mul_le_mul_of_nonneg_right hfkg1 hnn2) hfkg2
  exact le_trans hstep (probZ2_mono (fun x _ => half_bounds x) himp)
private def c_long : ℝ := (1 / 512 : ℝ) ^ 120 * (1 / 2 : ℝ) ^ 119
private lemma c_long_pos : 0 < c_long := by unfold c_long; positivity
private lemma c_long_le_half : c_long ≤ 1 / 2 := by
  unfold c_long
  have h1 : (1 / 512 : ℝ) ^ 120 ≤ 1 / 2 := le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 1 ≤ 120)) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ 119 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith
private lemma exists_long_crossing_scale (M : ℕ) :
    ∃ (H : ℕ), Even H ∧ ∃ (hH_ge : max 100 (100 * M) ≤ H),
      c_long ≤ P_LR 0 (10 * (H : ℤ)) 0 (H : ℤ) (by omega)
        (by have := le_trans (le_max_left 100 (100 * M)) hH_ge; omega) := by
  rcases exists_good_even_scale M with ⟨k₀, hk₀, hW₀_ge⟩
  have hk₀_100 : 100 ≤ k₀ := le_trans (le_max_left 100 (100 * M)) hk₀
  have hk₀_M : 100 * M ≤ k₀ := le_trans (le_max_right 100 (100 * M)) hk₀
  let m : ℕ := 2 * k₀
  let k₁ : ℕ := (19 * k₀) / 10
  let W₀ : ℕ := 2 * k₁
  let h : ℕ := hScale m (by omega)
  let H : ℕ := 2 * h
  have hh_spec := hScale_spec m (by omega)
  have hh_ge := (hScale_ge_quarter m (by omega)).1
  have hh_le := hScale_le_three m (by omega)
  have hBT_m : (1 / 4 : ℝ) < P_BT 0 (m : ℤ) 0 (h : ℤ) (by omega) (by have := hh_spec.1; omega) :=
    P_BT_hScale_gt_quarter m (by omega)
  have hH_even : Even H := ⟨h, by dsimp [H]; omega⟩
  have hH_ge : max 100 (100 * M) ≤ H := by
    exact max_le (by omega) (by omega)
  refine ⟨H, hH_even, hH_ge, ?_⟩
  by_cases hten : (1 / 2 : ℝ) ≤ P_LR 0 (10 * (H : ℤ)) 0 (H : ℤ) (by omega) (by omega)
  · exact le_trans c_long_le_half hten
  ·
    have hW0_le_10H : k₁ ≤ 5 * H := by omega
    let S_good : Finset ℕ := (Finset.Icc k₁ (5 * H)).filter
      (fun k => (1 / 2 : ℝ) ≤ P_LR 0 (2 * (k : ℤ)) 0 (H : ℤ) (by omega) (by omega))
    have hk1_in : k₁ ∈ S_good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hW0_le_10H⟩, ?_⟩
      refine le_trans hW₀_ge (le_of_eq (P_LR_congr rfl ?_ rfl ?_))
      · dsimp only [W₀, k₁]; push_cast; ring
      · dsimp only [H, h, m]; push_cast; ring
    have hS_ne : S_good.Nonempty := ⟨k₁, hk1_in⟩
    let kStar := S_good.max' hS_ne
    have hkStar_in : kStar ∈ S_good := Finset.max'_mem S_good hS_ne
    have hkStar_ge : k₁ ≤ kStar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkStar_in).1).1
    have hkStar_le : kStar ≤ 5 * H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkStar_in).1).2
    have hkStar_LR : (1 / 2 : ℝ) ≤ P_LR 0 (2 * (kStar : ℤ)) 0 (H : ℤ) (by omega) (by omega) :=
      (Finset.mem_filter.mp hkStar_in).2
    have hkStar_lt : kStar < 5 * H := by
      by_contra hge; push Not at hge
      have heq : kStar = 5 * H := le_antisymm hkStar_le hge
      have hconv : P_LR 0 (2 * (kStar : ℤ)) 0 (H : ℤ) (by omega) (by omega) =
          P_LR 0 (10 * (H : ℤ)) 0 (H : ℤ) (by omega) (by omega) :=
        P_LR_congr rfl (by omega) rfl rfl
      rw [hconv] at hkStar_LR; exact hten hkStar_LR
    have hkStar1_not : ¬ ((1 / 2 : ℝ) ≤ P_LR 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega)) := by
      intro hge
      have hmem : kStar + 1 ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have hle := Finset.le_max' S_good (kStar + 1) hmem
      omega
    have hBT_ov : (1 / 2 : ℝ) < P_BT 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega) := by
      have hsum := P_LR_add_P_BT (a := 0) (b := 2 * ((kStar + 1 : ℕ) : ℤ)) (c := 0) (d := (H : ℤ))
        (by omega) (by omega)
      linarith
    let W : ℕ := 2 * kStar
    have hdouble : (1 / 512 : ℝ) ≤ P_LR 0 ((2 * W - m : ℕ) : ℤ) 0 (H : ℤ) (by omega) (by omega) := by
      have hS1_eq : (1 / 2 : ℝ) ≤ P_LR 0 (W : ℤ) 0 (2 * (h : ℤ)) (by omega) (by have := hh_spec.1; omega) :=
        le_trans hkStar_LR (le_of_eq (P_LR_congr rfl (by omega) rfl (by omega)))
      have hd := P_LR_double_ge (m := m) (h := h) (W := W) (by omega) ⟨k₀, by dsimp [m]; omega⟩
        ⟨kStar, by dsimp [W]; omega⟩ (by omega) hh_spec.1 hh_spec.2 (le_of_lt hBT_m) hS1_eq
      exact le_trans hd (le_of_eq (P_LR_congr rfl rfl rfl (by omega)))
    let d : ℕ := kStar - k₀ - 1
    let L0 : ℕ := 2 * W - m
    have hd_ge : k₀ / 2 ≤ d := by omega
    have hL0_eq : L0 = (2 * d) + (2 * (kStar + 1)) := by omega
    have hglue_ind : ∀ t : ℕ,
        (1 / 512 : ℝ) ^ (t + 1) * (1 / 2 : ℝ) ^ t ≤
        P_LR 0 ((L0 + t * (2 * d) : ℕ) : ℤ) 0 (H : ℤ) (by omega) (by omega) := by
      intro t
      induction t with
      | zero =>
        simpa [pow_one, pow_zero, mul_one] using hdouble
      | succ s ih =>
        let a₂ : ℤ := ((s + 1 : ℕ) : ℤ) * (2 * (d : ℤ))
        let b₁ : ℤ := ((L0 + s * (2 * d) : ℕ) : ℤ)
        let b₂ : ℤ := ((L0 + (s + 1) * (2 * d) : ℕ) : ℤ)
        have ha2_le_b1 : a₂ ≤ b₁ := by
          have h1 : (s + 1) * (2 * d) ≤ L0 + s * (2 * d) := by
            have : (s + 1) * (2 * d) = 2 * d + s * (2 * d) := by ring
            omega
          have h2 : (((s + 1) * (2 * d) : ℕ) : ℤ) ≤ ((L0 + s * (2 * d) : ℕ) : ℤ) := by exact_mod_cast h1
          dsimp only [a₂, b₁]; push_cast at h2 ⊢; linarith
        have hb1_le_b2 : b₁ ≤ b₂ := by
          have h1 : L0 + s * (2 * d) ≤ L0 + (s + 1) * (2 * d) := by
            have : (s + 1) * (2 * d) = 2 * d + s * (2 * d) := by ring
            omega
          change ((L0 + s * (2 * d) : ℕ) : ℤ) ≤ ((L0 + (s + 1) * (2 * d) : ℕ) : ℤ)
          exact_mod_cast h1
        have hstep := P_LR_glue (a₁ := 0) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (c := 0) (d := (H : ℤ))
          (by dsimp [a₂]; positivity) ha2_le_b1 hb1_le_b2 (by omega)
        have hov_eq : P_BT a₂ b₁ 0 (H : ℤ) ha2_le_b1 (by omega) =
            P_BT 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega) := by
          have hsh := P_BT_shiftH (((s + 1) * d : ℕ) : ℤ) (a := 0) (b := 2 * ((kStar + 1 : ℕ) : ℤ))
            (c := 0) (d := (H : ℤ)) (by omega) (by omega)
          rw [← hsh]
          exact P_BT_congr (by dsimp [a₂]; ring) (by dsimp [b₁]; push_cast [hL0_eq]; ring) rfl rfl
        have hR2_eq : P_LR a₂ b₂ 0 (H : ℤ) (le_trans ha2_le_b1 hb1_le_b2) (by omega) =
            P_LR 0 (L0 : ℤ) 0 (H : ℤ) (by omega) (by omega) := by
          have hsh := P_LR_shiftH (((s + 1) * d : ℕ) : ℤ) (a := 0) (b := (L0 : ℤ))
            (c := 0) (d := (H : ℤ)) (by omega) (by omega)
          rw [← hsh]
          exact P_LR_congr (by dsimp [a₂]; ring) (by dsimp [b₂]; ring) rfl rfl
        rw [hov_eq, hR2_eq] at hstep
        have h1 : (1 / 512 : ℝ) ^ (s + 1) * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) * (1 / 512 : ℝ) ≤
            P_LR 0 b₁ 0 (H : ℤ) (by omega) (by omega) *
            P_BT 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega) *
            P_LR 0 (L0 : ℤ) 0 (H : ℤ) (by omega) (by omega) := by
          have hpos2 : (0 : ℝ) ≤ P_LR 0 b₁ 0 (H : ℤ) (by omega) (by omega) := prob_nonneg (fun x => half_bounds x.val) _
          have hpos3 : (0 : ℝ) ≤ P_BT 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega) :=
            prob_nonneg (fun x => half_bounds x.val) _
          have hprod1 : (1 / 512 : ℝ) ^ (s + 1) * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ≤
              P_LR 0 b₁ 0 (H : ℤ) (by omega) (by omega) *
              P_BT 0 (2 * ((kStar + 1 : ℕ) : ℤ)) 0 (H : ℤ) (by omega) (by omega) :=
            mul_le_mul ih (le_of_lt hBT_ov) (by norm_num) hpos2
          exact mul_le_mul hprod1 hdouble (by norm_num) (mul_nonneg hpos2 hpos3)
        have hpow : (1 / 512 : ℝ) ^ (s + 1 + 1) * (1 / 2 : ℝ) ^ (s + 1) =
            (1 / 512 : ℝ) ^ (s + 1) * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) * (1 / 512 : ℝ) := by ring
        rw [hpow]
        exact le_trans h1 hstep
    have hwidth : 10 * H ≤ L0 + 119 * (2 * d) := by omega
    have h119 := hglue_ind 119
    have hanti := P_LR_anti_horiz (a₁ := 0) (b₁ := 10 * (H : ℤ))
      (a₂ := 0) (b₂ := ((L0 + 119 * (2 * d) : ℕ) : ℤ)) (c := 0) (d := (H : ℤ))
      (by omega) (by omega) (by omega) le_rfl (by omega)
    exact le_trans h119 hanti
private def c_frame : ℝ := c_long ^ 2 * (1 / 4 : ℝ)
private lemma c_frame_bounds : 0 < c_frame ∧ c_frame < 1 := by
  unfold c_frame
  have hpos := c_long_pos
  have hle := c_long_le_half
  constructor
  · positivity
  · nlinarith
private lemma annulusArmT_step_bound (M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, M + 1 ≤ N ∧
      probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (annulusArmT M N) ≤ 1 - c_frame := by
  rcases exists_long_crossing_scale M with ⟨H, ⟨kH, hkH⟩, hH_ge, hH_LR⟩
  have hH_100 : 100 ≤ H := le_trans (le_max_left 100 (100 * M)) hH_ge
  have hH_M : 100 * M ≤ H := le_trans (le_max_right 100 (100 * M)) hH_ge
  have hH_cast : (H : ℤ) = 2 * (kH : ℤ) := by omega
  let N : ℕ := 6 * H
  refine ⟨N, by omega, ?_⟩
  let Btop := rectStrip (-5 * (H : ℤ)) (5 * (H : ℤ)) (H : ℤ) (2 * (H : ℤ)) (by omega) (by omega)
  let Bbot := rectStrip (-5 * (H : ℤ)) (5 * (H : ℤ)) (-2 * (H : ℤ)) (-(H : ℤ)) (by omega) (by omega)
  let Bleft := rectStrip (-5 * (H : ℤ)) (-(H : ℤ)) (-2 * (H : ℤ)) (2 * (H : ℤ)) (by omega) (by omega)
  let Bright := rectStrip (H : ℤ) (5 * (H : ℤ)) (-2 * (H : ℤ)) (2 * (H : ℤ)) (by omega) (by omega)
  have hbar_sub : ∀ {a b c d : ℤ} (hab : a ≤ b) (hcd : c + 1 ≤ d),
      -5 * (H : ℤ) ≤ a → b ≤ 5 * (H : ℤ) → -2 * (H : ℤ) ≤ c → d ≤ 2 * (H : ℤ) →
      stripSet (rectStrip a b c d hab hcd) ⊆ box N := fun hab hcd ha hb hc hd u hu => by
    rcases mem_rectStrip.mp hu with ⟨h1, h2, h3, h4⟩
    rw [mem_box]; unfold lInf
    have hx : |u.1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hy : |u.2| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact max_le hx hy
  have htop_sub : stripSet Btop ⊆ box N := hbar_sub _ _ (by omega) (by omega) (by omega) (by omega)
  have hbot_sub : stripSet Bbot ⊆ box N := hbar_sub _ _ (by omega) (by omega) (by omega) (by omega)
  have hleft_sub : stripSet Bleft ⊆ box N := hbar_sub _ _ (by omega) (by omega) (by omega) (by omega)
  have hright_sub : stripSet Bright ⊆ box N := hbar_sub _ _ (by omega) (by omega) (by omega) (by omega)
  have hflip_LR : ∀ s : StripSpec,
      probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossLR s false) =
      probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossLR s true) := fun s => by
    rw [← probZ2_bit_flip_half (CrossLR s true) (crossLR_dependsOn s true)]
    refine probZ2_congr fun ω => ?_
    constructor <;> rintro ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩ <;>
      exact ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨(h3 x hx).1, by
        have hvx := (h3 x hx).2; dsimp only at hvx ⊢
        cases h : extOf (stripSet s) ω x <;> simp [h] at hvx ⊢⟩, h4⟩
  have hflip_BT : ∀ s : StripSpec,
      probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossBT s false) =
      probZ2 (stripSet s) (fun _ => (1 / 2 : ℝ)) (CrossBT s true) := fun s => by
    rw [← probZ2_bit_flip_half (CrossBT s true) (crossBT_dependsOn s true)]
    refine probZ2_congr fun ω => ?_
    constructor <;> rintro ⟨u, v, hu, hv, P, h1, h2, h3, h4⟩ <;>
      exact ⟨u, v, hu, hv, P, h1, h2, fun x hx => ⟨(h3 x hx).1, by
        have hvx := (h3 x hx).2; dsimp only at hvx ⊢
        cases h : extOf (stripSet s) ω x <;> simp [h] at hvx ⊢⟩, h4⟩
  have hP_top : c_long ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (CrossLR Btop false) := by
    rw [probZ2_restrict htop_sub _ (crossLR_dependsOn Btop false), hflip_LR]
    have h1 := P_LR_shiftH (-5 * (kH : ℤ)) (a := 0) (b := 10 * (H : ℤ)) (c := 0) (d := (H : ℤ)) (by omega) (by omega)
    have h2 := P_LR_shiftV (kH : ℤ) (a := 0 + 2 * (-5 * (kH : ℤ))) (b := 10 * (H : ℤ) + 2 * (-5 * (kH : ℤ)))
      (c := 0) (d := (H : ℤ)) (by omega) (by omega)
    have heq : probZ2 (stripSet Btop) (fun _ => (1 / 2 : ℝ)) (CrossLR Btop true) =
        P_LR 0 (10 * (H : ℤ)) 0 (H : ℤ) (by omega) (by omega) := by
      rw [← h1, ← h2]
      exact P_LR_congr (by omega) (by omega) (by omega) (by omega)
    linarith
  have hP_bot : c_long ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (CrossLR Bbot false) := by
    rw [probZ2_restrict hbot_sub _ (crossLR_dependsOn Bbot false), hflip_LR]
    have h1 := P_LR_shiftH (-5 * (kH : ℤ)) (a := 0) (b := 10 * (H : ℤ)) (c := 0) (d := (H : ℤ)) (by omega) (by omega)
    have h2 := P_LR_shiftV (-2 * (kH : ℤ)) (a := 0 + 2 * (-5 * (kH : ℤ))) (b := 10 * (H : ℤ) + 2 * (-5 * (kH : ℤ)))
      (c := 0) (d := (H : ℤ)) (by omega) (by omega)
    have heq : probZ2 (stripSet Bbot) (fun _ => (1 / 2 : ℝ)) (CrossLR Bbot true) =
        P_LR 0 (10 * (H : ℤ)) 0 (H : ℤ) (by omega) (by omega) := by
      rw [← h1, ← h2]
      exact P_LR_congr (by omega) (by omega) (by omega) (by omega)
    linarith
  have hsq4H : (1 / 2 : ℝ) ≤ P_BT 0 (4 * (H : ℤ)) 0 (4 * (H : ℤ)) (by omega) (by omega) := by
    have h := P_BT_square_ge_half (2 * H) (by omega)
    exact le_trans h (le_of_eq (P_BT_congr rfl (by push_cast; ring) rfl (by push_cast; ring)))
  have hP_left : (1 / 2 : ℝ) ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (CrossBT Bleft false) := by
    rw [probZ2_restrict hleft_sub _ (crossBT_dependsOn Bleft false), hflip_BT]
    have h1 := P_BT_shiftH (-5 * (kH : ℤ)) (a := 0) (b := 4 * (H : ℤ)) (c := 0) (d := 4 * (H : ℤ)) (by omega) (by omega)
    have h2 := P_BT_shiftV (-2 * (kH : ℤ)) (a := 0 + 2 * (-5 * (kH : ℤ))) (b := 4 * (H : ℤ) + 2 * (-5 * (kH : ℤ)))
      (c := 0) (d := 4 * (H : ℤ)) (by omega) (by omega)
    have heq : probZ2 (stripSet Bleft) (fun _ => (1 / 2 : ℝ)) (CrossBT Bleft true) =
        P_BT 0 (4 * (H : ℤ)) 0 (4 * (H : ℤ)) (by omega) (by omega) := by
      rw [← h1, ← h2]
      exact P_BT_congr (by omega) (by omega) (by omega) (by omega)
    linarith
  have hP_right : (1 / 2 : ℝ) ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (CrossBT Bright false) := by
    rw [probZ2_restrict hright_sub _ (crossBT_dependsOn Bright false), hflip_BT]
    have h1 := P_BT_shiftH (kH : ℤ) (a := 0) (b := 4 * (H : ℤ)) (c := 0) (d := 4 * (H : ℤ)) (by omega) (by omega)
    have h2 := P_BT_shiftV (-2 * (kH : ℤ)) (a := 0 + 2 * (kH : ℤ)) (b := 4 * (H : ℤ) + 2 * (kH : ℤ))
      (c := 0) (d := 4 * (H : ℤ)) (by omega) (by omega)
    have heq : probZ2 (stripSet Bright) (fun _ => (1 / 2 : ℝ)) (CrossBT Bright true) =
        P_BT 0 (4 * (H : ℤ)) 0 (4 * (H : ℤ)) (by omega) (by omega) := by
      rw [← h1, ← h2]
      exact P_BT_congr (by omega) (by omega) (by omega) (by omega)
    linarith
  let Frame : (Z2 → Bool) → Prop := fun ω =>
    (CrossLR Btop false ω ∧ CrossLR Bbot false ω) ∧ (CrossBT Bleft false ω ∧ CrossBT Bright false ω)
  have hdec12 : DecreasingZ2 (fun ω => CrossLR Btop false ω ∧ CrossLR Bbot false ω) :=
    fun _ _ hle ⟨h1, h2⟩ => ⟨crossLR_decreasing Btop _ _ hle h1, crossLR_decreasing Bbot _ _ hle h2⟩
  have hdec34 : DecreasingZ2 (fun ω => CrossBT Bleft false ω ∧ CrossBT Bright false ω) :=
    fun _ _ hle ⟨h1, h2⟩ => ⟨crossBT_decreasing Bleft _ _ hle h1, crossBT_decreasing Bright _ _ hle h2⟩
  have hfkg12 := probZ2_fkg_decreasing (W := box N) (fun x _ => half_bounds x)
    (crossLR_decreasing Btop) (crossLR_decreasing Bbot)
  have hfkg34 := probZ2_fkg_decreasing (W := box N) (fun x _ => half_bounds x)
    (crossBT_decreasing Bleft) (crossBT_decreasing Bright)
  have hfkg_all := probZ2_fkg_decreasing (W := box N) (fun x _ => half_bounds x) hdec12 hdec34
  have hP_frame : c_frame ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ)) Frame := by
    have hpos_l := c_long_pos
    have h12 : c_long ^ 2 ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ))
        (fun ω => CrossLR Btop false ω ∧ CrossLR Bbot false ω) := by nlinarith
    have h34 : (1 / 4 : ℝ) ≤ probZ2 (box N) (fun _ => (1 / 2 : ℝ))
        (fun ω => CrossBT Bleft false ω ∧ CrossBT Bright false ω) := by nlinarith
    unfold c_frame Frame; nlinarith
  have hblock : ∀ ω, Frame ω → ¬ annulusArmT M N ω := by
    intro ω ⟨⟨hFtop, hFbot⟩, ⟨hFleft, hFright⟩⟩ ⟨a, ha, b, hb, P, hPh, hPl, hPm, hPc⟩
    have ha_lInf : lInf a = (M : ℤ) := mem_bdyBox.mp ha
    have hb_lInf : lInf b = (N : ℤ) := mem_bdyBox.mp hb
    have ha_in : -((H : ℤ)) < a.1 ∧ a.1 < (H : ℤ) ∧ -(H : ℤ) < 2 * a.2 + a.1 ∧ 2 * a.2 + a.1 < (H : ℤ) := by
      unfold lInf at ha_lInf
      have hx := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq ha_lInf))
      have hy := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq ha_lInf))
      omega
    let hitOuter : Z2 → Prop := fun z =>
      5 * (H : ℤ) ≤ z.1 ∨ z.1 ≤ -5 * (H : ℤ) ∨ 2 * (H : ℤ) - 1 ≤ 2 * z.2 + z.1 ∨ 2 * z.2 + z.1 ≤ -2 * (H : ℤ) + 1
    have hb_out : hitOuter b := by
      by_contra hnot; dsimp only [hitOuter] at hnot; push Not at hnot
      unfold lInf at hb_lInf
      have h1 : |b.1| ≤ 5 * (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h2 : |b.2| ≤ 4 * (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h3 : max |b.1| |b.2| ≤ 5 * (H : ℤ) := max_le h1 (by omega)
      omega
    rcases path_first_hit_dropLast (T := hitOuter) hPh hPl hb_out hPc with
      ⟨Q, w, hQp, hQh, hQl, hw_out, hQdrop, hQc⟩
    have hQ_true : ∀ x ∈ Q, ω x = true := fun x hx => (hPm x (hQp.subset hx)).2
    have hstep2y : ∀ u v : Z2, adjT u v → -2 ≤ (2 * u.2 + u.1) - (2 * v.2 + v.1) ∧
        (2 * u.2 + u.1) - (2 * v.2 + v.1) ≤ 2 := fun u v h => by
      rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hQ_inBig : ∀ x ∈ Q, -5 * (H : ℤ) ≤ x.1 ∧ x.1 ≤ 5 * (H : ℤ) ∧
        -2 * (H : ℤ) ≤ 2 * x.2 + x.1 ∧ 2 * x.2 + x.1 ≤ 2 * (H : ℤ) := by
      intro x hx
      by_cases hxw : x = w
      · subst x
        have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        have hdne : Q.dropLast ≠ [] := by
          intro hn; rw [hn, List.nil_append] at hQ_eq; rw [hQ_eq] at hQh; simp at hQh; subst hQh
          rcases hw_out with h | h | h | h <;> omega
        obtain ⟨prev, hprev⟩ : ∃ prev, Q.dropLast.getLast? = some prev :=
          ⟨Q.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
        have hadj : adjT prev w := by rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).2.2 prev hprev w rfl
        have hpnot : ¬ hitOuter prev := hQdrop prev (List.mem_of_getLast? hprev)
        dsimp only [hitOuter] at hpnot; push Not at hpnot
        have hdx := adjT_dx hadj; have hdy := hstep2y prev w hadj
        omega
      · have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        rw [hQ_eq] at hx
        rcases List.mem_append.mp hx with hxd | hxr
        · have hnot := hQdrop x hxd; dsimp only [hitOuter] at hnot; push Not at hnot; omega
        · simp at hxr; exact absurd hxr hxw
    have hQrev_h : Q.reverse.head? = some w := by rwa [List.head?_reverse]
    have hQrev_l : Q.reverse.getLast? = some a := by rwa [List.getLast?_reverse]
    have hQrev_c : Q.reverse.IsChain adjT := List.isChain_reverse.mpr (hQc.imp fun _ _ h => adjT_symm h)
    have hQrev_inBig : ∀ x ∈ Q.reverse, -5 * (H : ℤ) ≤ x.1 ∧ x.1 ≤ 5 * (H : ℤ) ∧
        -2 * (H : ℤ) ≤ 2 * x.2 + x.1 ∧ 2 * x.2 + x.1 ≤ 2 * (H : ℤ) := fun x hx =>
      hQ_inBig x (List.mem_reverse.mp hx)
    have hQrev_true : ∀ x ∈ Q.reverse, ω x = true := fun x hx => hQ_true x (List.mem_reverse.mp hx)
    rcases hw_out with hwR | hwL | hwT | hwB
    ·
      rcases path_first_hit_dropLast (T := fun z => z.1 ≤ (H : ℤ)) hQrev_h hQrev_l (by omega) hQrev_c with
        ⟨Rrev, z0, hRp, hRh, hRl, hz0_le, hRdrop, hRc⟩
      have hR_h : Rrev.reverse.head? = some z0 := by rwa [List.head?_reverse]
      have hR_l : Rrev.reverse.getLast? = some w := by rwa [List.getLast?_reverse]
      have hR_c : Rrev.reverse.IsChain adjT := List.isChain_reverse.mpr (hRc.imp fun _ _ h => adjT_symm h)
      have hR_mem : ∀ x ∈ Rrev.reverse, x ∈ stripSet Bright ∧ ω x = true := fun x hx => by
        have hxQr := hRp.subset (List.mem_reverse.mp hx)
        have hbig := hQrev_inBig x hxQr
        have hx_ge : (H : ℤ) ≤ x.1 := by
          by_cases hxz : x = z0
          · subst x
            have hRne : Rrev ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : Rrev = Rrev.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : Rrev.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            have hdne : Rrev.dropLast ≠ [] := by
              intro hn; rw [hn, List.nil_append] at hR_eq; rw [hR_eq] at hRh; simp at hRh; subst hRh; omega
            obtain ⟨prev, hprev⟩ : ∃ prev, Rrev.dropLast.getLast? = some prev :=
              ⟨Rrev.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
            have hadj : adjT prev z0 := by rw [hR_eq] at hRc; exact (List.isChain_append.mp hRc).2.2 prev hprev z0 rfl
            have hnot := hRdrop prev (List.mem_of_getLast? hprev)
            have hdx := adjT_dx hadj; omega
          · have hxR : x ∈ Rrev := List.mem_reverse.mp hx
            have hRne : Rrev ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : Rrev = Rrev.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : Rrev.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            rw [hR_eq] at hxR; rcases List.mem_append.mp hxR with hxd | hxr
            · have := hRdrop x hxd; omega
            · simp at hxr; exact absurd hxr hxz
        exact ⟨mem_rectStrip.mpr ⟨hx_ge, hbig.2.1, hbig.2.2.1, hbig.2.2.2⟩, hQrev_true x hxQr⟩
      have hz0_eq : z0.1 = Bright.a := by
        have := (mem_rectStrip.mp (hR_mem z0 (List.mem_of_head? hR_h)).1).1; dsimp [Bright, rectStrip]; omega
      have hw_eq : w.1 = Bright.b := by
        have := (hQ_inBig w (List.mem_of_getLast? hQl)).2.1; dsimp [Bright, rectStrip]; omega
      exact strip_cross_disjoint Bright ω ⟨⟨z0, w, hz0_eq, hw_eq, Rrev.reverse, hR_h, hR_l, hR_mem, hR_c⟩, hFright⟩
    ·
      rcases path_first_hit_dropLast (T := fun z => -(H : ℤ) ≤ z.1) hQrev_h hQrev_l (by omega) hQrev_c with
        ⟨R, z0, hRp, hRh, hRl, hz0_ge, hRdrop, hRc⟩
      have hR_mem : ∀ x ∈ R, x ∈ stripSet Bleft ∧ ω x = true := fun x hx => by
        have hxQr := hRp.subset hx
        have hbig := hQrev_inBig x hxQr
        have hx_le : x.1 ≤ -(H : ℤ) := by
          by_cases hxz : x = z0
          · subst x
            have hRne : R ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : R = R.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : R.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            have hdne : R.dropLast ≠ [] := by
              intro hn; rw [hn, List.nil_append] at hR_eq; rw [hR_eq] at hRh; simp at hRh; subst hRh; omega
            obtain ⟨prev, hprev⟩ : ∃ prev, R.dropLast.getLast? = some prev :=
              ⟨R.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
            have hadj : adjT prev z0 := by rw [hR_eq] at hRc; exact (List.isChain_append.mp hRc).2.2 prev hprev z0 rfl
            have hnot := hRdrop prev (List.mem_of_getLast? hprev)
            have hdx := adjT_dx hadj; omega
          · have hRne : R ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : R = R.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : R.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            rw [hR_eq] at hx; rcases List.mem_append.mp hx with hxd | hxr
            · have := hRdrop x hxd; omega
            · simp at hxr; exact absurd hxr hxz
        exact ⟨mem_rectStrip.mpr ⟨hbig.1, hx_le, hbig.2.2.1, hbig.2.2.2⟩, hQrev_true x hxQr⟩
      have hw_eq : w.1 = Bleft.a := by
        have := (hQ_inBig w (List.mem_of_getLast? hQl)).1; dsimp [Bleft, rectStrip]; omega
      have hz0_eq : z0.1 = Bleft.b := by
        have := (mem_rectStrip.mp (hR_mem z0 (List.mem_of_getLast? hRl)).1).2.1; dsimp [Bleft, rectStrip]; omega
      exact strip_cross_disjoint Bleft ω ⟨⟨w, z0, hw_eq, hz0_eq, R, hRh, hRl, hR_mem, hRc⟩, hFleft⟩
    ·
      rcases path_first_hit_dropLast (T := fun z => 2 * z.2 + z.1 ≤ (H : ℤ) + 1) hQrev_h hQrev_l (by omega) hQrev_c with
        ⟨Rrev, z0, hRp, hRh, hRl, hz0_le, hRdrop, hRc⟩
      have hR_h : Rrev.reverse.head? = some z0 := by rwa [List.head?_reverse]
      have hR_l : Rrev.reverse.getLast? = some w := by rwa [List.getLast?_reverse]
      have hR_c : Rrev.reverse.IsChain adjT := List.isChain_reverse.mpr (hRc.imp fun _ _ h => adjT_symm h)
      have hR_mem : ∀ x ∈ Rrev.reverse, x ∈ stripSet Btop ∧ ω x = true := fun x hx => by
        have hxQr := hRp.subset (List.mem_reverse.mp hx)
        have hbig := hQrev_inBig x hxQr
        have hx_ge : (H : ℤ) ≤ 2 * x.2 + x.1 := by
          by_cases hxz : x = z0
          · subst x
            have hRne : Rrev ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : Rrev = Rrev.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : Rrev.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            have hdne : Rrev.dropLast ≠ [] := by
              intro hn; rw [hn, List.nil_append] at hR_eq; rw [hR_eq] at hRh; simp at hRh; subst hRh; omega
            obtain ⟨prev, hprev⟩ : ∃ prev, Rrev.dropLast.getLast? = some prev :=
              ⟨Rrev.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
            have hadj : adjT prev z0 := by rw [hR_eq] at hRc; exact (List.isChain_append.mp hRc).2.2 prev hprev z0 rfl
            have hnot := hRdrop prev (List.mem_of_getLast? hprev)
            have hdy := hstep2y prev z0 hadj; omega
          · have hxR : x ∈ Rrev := List.mem_reverse.mp hx
            have hRne : Rrev ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : Rrev = Rrev.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : Rrev.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            rw [hR_eq] at hxR; rcases List.mem_append.mp hxR with hxd | hxr
            · have := hRdrop x hxd; omega
            · simp at hxr; exact absurd hxr hxz
        exact ⟨mem_rectStrip.mpr ⟨hbig.1, hbig.2.1, hx_ge, hbig.2.2.2⟩, hQrev_true x hxQr⟩
      have hz0_bot : z0.2 = Btop.yBot z0.1 :=
        yBot_rectStrip.mpr ⟨(mem_rectStrip.mp (hR_mem z0 (List.mem_of_head? hR_h)).1).2.2.1, hz0_le⟩
      have hw_top : w.2 = Btop.yTop w.1 :=
        yTop_rectStrip.mpr ⟨hwT, (hQ_inBig w (List.mem_of_getLast? hQl)).2.2.2⟩
      have hLR_t : CrossLR Btop true (fun u => !(ω u)) := by
        rcases hFtop with ⟨p1, p2, hp1, hp2, L, h1, h2, h3, h4⟩
        exact ⟨p1, p2, hp1, hp2, L, h1, h2, fun x hx => ⟨(h3 x hx).1, by simp [(h3 x hx).2]⟩, h4⟩
      have hBT_f : CrossBT Btop false (fun u => !(ω u)) :=
        ⟨z0, w, hz0_bot, hw_top, Rrev.reverse, hR_h, hR_l,
          fun x hx => ⟨(hR_mem x hx).1, by simp [(hR_mem x hx).2]⟩, hR_c⟩
      exact strip_cross_disjoint Btop (fun u => !(ω u)) ⟨hLR_t, hBT_f⟩
    ·
      rcases path_first_hit_dropLast (T := fun z => -(H : ℤ) - 1 ≤ 2 * z.2 + z.1) hQrev_h hQrev_l (by omega) hQrev_c with
        ⟨R, z0, hRp, hRh, hRl, hz0_ge, hRdrop, hRc⟩
      have hR_mem : ∀ x ∈ R, x ∈ stripSet Bbot ∧ ω x = true := fun x hx => by
        have hxQr := hRp.subset hx
        have hbig := hQrev_inBig x hxQr
        have hx_le : 2 * x.2 + x.1 ≤ -(H : ℤ) := by
          by_cases hxz : x = z0
          · subst x
            have hRne : R ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : R = R.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : R.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            have hdne : R.dropLast ≠ [] := by
              intro hn; rw [hn, List.nil_append] at hR_eq; rw [hR_eq] at hRh; simp at hRh; subst hRh; omega
            obtain ⟨prev, hprev⟩ : ∃ prev, R.dropLast.getLast? = some prev :=
              ⟨R.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
            have hadj : adjT prev z0 := by rw [hR_eq] at hRc; exact (List.isChain_append.mp hRc).2.2 prev hprev z0 rfl
            have hnot := hRdrop prev (List.mem_of_getLast? hprev)
            have hdy := hstep2y prev z0 hadj; omega
          · have hRne : R ≠ [] := by intro hn; simp [hn] at hRh
            have hR_eq : R = R.dropLast ++ [z0] := by
              have hgl := List.dropLast_append_getLast hRne
              have hlast : R.getLast hRne = z0 := by rw [List.getLast?_eq_some_getLast hRne] at hRl; exact Option.some.inj hRl
              rw [← hlast]; exact hgl.symm
            rw [hR_eq] at hx; rcases List.mem_append.mp hx with hxd | hxr
            · have := hRdrop x hxd; omega
            · simp at hxr; exact absurd hxr hxz
        exact ⟨mem_rectStrip.mpr ⟨hbig.1, hbig.2.1, hbig.2.2.1, hx_le⟩, hQrev_true x hxQr⟩
      have hw_bot : w.2 = Bbot.yBot w.1 :=
        yBot_rectStrip.mpr ⟨(hQ_inBig w (List.mem_of_getLast? hQl)).2.2.1, hwB⟩
      have hz0_top : z0.2 = Bbot.yTop z0.1 :=
        yTop_rectStrip.mpr ⟨hz0_ge, (mem_rectStrip.mp (hR_mem z0 (List.mem_of_getLast? hRl)).1).2.2.2⟩
      have hLR_t : CrossLR Bbot true (fun u => !(ω u)) := by
        rcases hFbot with ⟨p1, p2, hp1, hp2, L, h1, h2, h3, h4⟩
        exact ⟨p1, p2, hp1, hp2, L, h1, h2, fun x hx => ⟨(h3 x hx).1, by simp [(h3 x hx).2]⟩, h4⟩
      have hBT_f : CrossBT Bbot false (fun u => !(ω u)) :=
        ⟨w, z0, hw_bot, hz0_top, R, hRh, hRl,
          fun x hx => ⟨(hR_mem x hx).1, by simp [(hR_mem x hx).2]⟩, hRc⟩
      exact strip_cross_disjoint Bbot (fun u => !(ω u)) ⟨hLR_t, hBT_f⟩
  have hle_compl : probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (annulusArmT M N) ≤
      probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (fun ω => ¬ Frame ω) :=
    probZ2_mono (fun x _ => half_bounds x) (fun ω hA hF => hblock ω hF hA)
  have hcompl : probZ2 (box N) (fun _ => (1 / 2 : ℝ)) (fun ω => ¬ Frame ω) =
      1 - probZ2 (box N) (fun _ => (1 / 2 : ℝ)) Frame := prob_compl _ _
  linarith
private lemma annulusArmT_split {r R1 R2 : ℕ} (h1 : r ≤ R1) (h2 : R1 + 1 ≤ R2) {ω : Z2 → Bool}
    (hA : annulusArmT r R2 ω) :
    annulusArmT r R1 ω ∧ annulusArmT (R1 + 1) R2 ω := by
  rcases hA with ⟨a, ha, b, hb, P, hPh, hPl, hPm, hPc⟩
  have ha_lInf : lInf a = (r : ℤ) := mem_bdyBox.mp ha
  have hb_lInf : lInf b = (R2 : ℤ) := mem_bdyBox.mp hb
  have hstep_lInf : ∀ u v : Z2, adjT u v → lInf u ≤ lInf v + 1 ∧ lInf v ≤ lInf u + 1 := by
    have habs1 : ∀ x y : ℤ, -1 ≤ x - y → x - y ≤ 1 → |x| ≤ |y| + 1 := fun x y h1 h2 =>
      abs_le.mpr ⟨by have := neg_le_abs y; omega, by have := le_abs_self y; omega⟩
    intro u v h
    have hcoord : (-1 ≤ u.1 - v.1 ∧ u.1 - v.1 ≤ 1) ∧ (-1 ≤ u.2 - v.2 ∧ u.2 - v.2 ≤ 1) := by
      rcases adjT_diff h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    unfold lInf
    refine ⟨max_le (le_trans (habs1 u.1 v.1 hcoord.1.1 hcoord.1.2) (add_le_add (le_max_left _ _) le_rfl))
                   (le_trans (habs1 u.2 v.2 hcoord.2.1 hcoord.2.2) (add_le_add (le_max_right _ _) le_rfl)),
            max_le (le_trans (habs1 v.1 u.1 (by omega) (by omega)) (add_le_add (le_max_left _ _) le_rfl))
                   (le_trans (habs1 v.2 u.2 (by omega) (by omega)) (add_le_add (le_max_right _ _) le_rfl))⟩
  constructor
  ·
    rcases path_first_hit_dropLast (T := fun z => (R1 : ℤ) ≤ lInf z) hPh hPl (by omega) hPc with
      ⟨Q, w, hQp, hQh, hQl, hw_ge, hQdrop, hQc⟩
    have hw_eq : lInf w = (R1 : ℤ) := by
      by_cases hQ1 : Q = [w]
      · rw [hQ1] at hQh; simp at hQh; subst hQh; omega
      · have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        have hdne : Q.dropLast ≠ [] := by intro hn; rw [hn, List.nil_append] at hQ_eq; exact hQ1 hQ_eq
        obtain ⟨prev, hprev⟩ : ∃ prev, Q.dropLast.getLast? = some prev :=
          ⟨Q.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
        have hadj : adjT prev w := by rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).2.2 prev hprev w rfl
        have hnot := hQdrop prev (List.mem_of_getLast? hprev)
        have hst := (hstep_lInf prev w hadj).2; omega
    refine ⟨a, ha, w, mem_bdyBox.mpr hw_eq, Q, hQh, hQl, ?_, hQc⟩
    intro x hx
    have ⟨hxA, hωx⟩ := hPm x (hQp.subset hx)
    have hge := (Finset.mem_filter.mp hxA).2
    have hle : lInf x ≤ (R1 : ℤ) := by
      by_cases hxw : x = w
      · subst x; exact le_of_eq hw_eq
      · have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        rw [hQ_eq] at hx; rcases List.mem_append.mp hx with hxd | hxr
        · have := hQdrop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    exact ⟨Finset.mem_filter.mpr ⟨mem_box.mpr hle, hge⟩, hωx⟩
  ·
    have hPr_h : P.reverse.head? = some b := by rwa [List.head?_reverse]
    have hPr_l : P.reverse.getLast? = some a := by rwa [List.getLast?_reverse]
    have hPr_c : P.reverse.IsChain adjT := List.isChain_reverse.mpr (hPc.imp fun _ _ h => adjT_symm h)
    rcases path_first_hit_dropLast (T := fun z => lInf z ≤ ((R1 + 1 : ℕ) : ℤ)) hPr_h hPr_l (by omega) hPr_c with
      ⟨Qrev, w, hQp, hQh, hQl, hw_le, hQdrop, hQc⟩
    have hw_eq : lInf w = ((R1 + 1 : ℕ) : ℤ) := by
      by_cases hQ1 : Qrev = [w]
      · rw [hQ1] at hQh; simp at hQh; subst hQh; omega
      · have hQne : Qrev ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Qrev = Qrev.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Qrev.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        have hdne : Qrev.dropLast ≠ [] := by intro hn; rw [hn, List.nil_append] at hQ_eq; exact hQ1 hQ_eq
        obtain ⟨prev, hprev⟩ : ∃ prev, Qrev.dropLast.getLast? = some prev :=
          ⟨Qrev.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
        have hadj : adjT prev w := by rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).2.2 prev hprev w rfl
        have hnot := hQdrop prev (List.mem_of_getLast? hprev)
        have hst := (hstep_lInf prev w hadj).1; omega
    refine ⟨w, mem_bdyBox.mpr hw_eq, b, hb, Qrev.reverse,
      by rwa [List.head?_reverse], by rwa [List.getLast?_reverse], ?_,
      List.isChain_reverse.mpr (hQc.imp fun _ _ h => adjT_symm h)⟩
    intro x hx
    have hxP := List.mem_reverse.mp (hQp.subset (List.mem_reverse.mp hx))
    have ⟨hxA, hωx⟩ := hPm x hxP
    have hle := (Finset.mem_filter.mp hxA).1
    have hge : ((R1 + 1 : ℕ) : ℤ) ≤ lInf x := by
      by_cases hxw : x = w
      · subst x; exact le_of_eq hw_eq.symm
      · have hxQ : x ∈ Qrev := List.mem_reverse.mp hx
        have hQne : Qrev ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Qrev = Qrev.dropLast ++ [w] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Qrev.getLast hQne = w := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        rw [hQ_eq] at hxQ; rcases List.mem_append.mp hxQ with hxd | hxr
        · have := hQdrop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    exact ⟨Finset.mem_filter.mpr ⟨hle, hge⟩, hωx⟩
private lemma annulusArmT_lt_cAG :
    ∃ n : ℕ, 20 ≤ n ∧
      probZ2 (box (n - 4)) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 (n - 4)) < cAG := by
  have hind : ∀ k : ℕ, ∃ R : ℕ, 16 ≤ R ∧
      probZ2 (box R) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 R) ≤ (1 - c_frame) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨16, le_rfl, ?_⟩
      rw [pow_zero]
      exact prob_le_one (fun x => half_bounds x.val) _
    | succ s ih =>
      rcases ih with ⟨R1, hR1, hprob1⟩
      rcases annulusArmT_step_bound (R1 + 1) (by omega) with ⟨R2, hR2, hprob2⟩
      refine ⟨R2, by omega, ?_⟩
      let S1 : Finset Z2 := (box R1).filter (fun u => (4 : ℤ) ≤ lInf u)
      let S2 : Finset Z2 := (box R2).filter (fun u => ((R1 + 1 : ℕ) : ℤ) ≤ lInf u)
      have hS1_sub : S1 ⊆ box R2 := Finset.Subset.trans (Finset.filter_subset _ _) (box_mono (by omega))
      have hS2_sub : S2 ⊆ box R2 := Finset.filter_subset _ _
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have h1 := mem_box.mp (Finset.mem_filter.mp hu1).1
        have h2 := (Finset.mem_filter.mp hu2).2
        omega
      have hle1 : probZ2 (box R2) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 R2) ≤
          probZ2 (box R2) (fun _ => (1 / 2 : ℝ)) (fun ω => annulusArmT 4 R1 ω ∧ annulusArmT (R1 + 1) R2 ω) :=
        probZ2_mono (fun x _ => half_bounds x) (fun ω h => annulusArmT_split (r := 4) (R1 := R1) (R2 := R2) (by omega) (by omega) h)
      have hindep := probZ2_indep hS1_sub hS2_sub hdisj (fun _ => (1 / 2 : ℝ))
        (annulusArmT_dependsOn 4 R1) (annulusArmT_dependsOn (R1 + 1) R2)
      have hR1_eq : probZ2 (box R2) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 R1) =
          probZ2 (box R1) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 R1) := by
        rw [probZ2_restrict hS1_sub _ (annulusArmT_dependsOn 4 R1),
            probZ2_restrict (Finset.filter_subset _ _) _ (annulusArmT_dependsOn 4 R1)]
        rfl
      rw [hindep, hR1_eq] at hle1
      have hcf := c_frame_bounds
      have hnn2 : 0 ≤ probZ2 (box R2) (fun _ => (1 / 2 : ℝ)) (annulusArmT (R1 + 1) R2) :=
        prob_nonneg (fun x => half_bounds x.val) _
      have hprod : probZ2 (box R1) (fun _ => (1 / 2 : ℝ)) (annulusArmT 4 R1) *
          probZ2 (box R2) (fun _ => (1 / 2 : ℝ)) (annulusArmT (R1 + 1) R2) ≤
          (1 - c_frame) ^ s * (1 - c_frame) :=
        mul_le_mul hprob1 hprob2 hnn2 (pow_nonneg (by linarith) s)
      rw [pow_succ]
      exact le_trans hle1 hprod
  have hcf := c_frame_bounds
  have hex_k : ∃ k : ℕ, (1 - c_frame) ^ k < cAG :=
    exists_pow_lt_of_lt_one cAG_pos (by linarith)
  rcases hex_k with ⟨k, hk⟩
  rcases hind k with ⟨R, hR, hprobR⟩
  refine ⟨R + 4, by omega, ?_⟩
  have hsub : R + 4 - 4 = R := by omega
  rw [hsub]
  exact lt_of_le_of_lt hprobR hk
end
end TriangularRSW
section MainReduction
open DCTSharpness hiding box
open AizenmanGrimmett
open TriangularRSW
private noncomputable abbrev box := DCTSharpness.box
private lemma thetaZ2_exp_decay_half :
    ∃ C₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, thetaZ2 n (1 / 2) ≤ C₀ * Real.exp (-c * (n : ℝ)) := by
  have hex_phi : ∃ S : Finset Z2, (0, 0) ∈ S ∧ phi (1 / 2) S < 1 := by
    by_contra hnot; push Not at hnot
    rcases annulusArmT_lt_cAG with ⟨n, hn, hlt⟩
    have hsup := supercritical_lower_bound (p₀ := 1 / 2) (p := 1 / 2 + cAG / 2)
      (by norm_num) (by linarith [cAG_pos]) (by linarith [cAG_le_half]) hnot n
    have hag := aizenman_grimmett_bound hn
    have hfrac : ((1 / 2 + cAG / 2) - 1 / 2) / (1 - 1 / 2) = cAG := by ring
    rw [hfrac] at hsup
    linarith
  rcases hex_phi with ⟨S, h0S, hphi⟩
  exact subcritical_exp_decay (p := 1 / 2) ⟨by norm_num, by norm_num⟩ h0S hphi
private def flipColouring {w r : ℕ} (a : CellColouring w r) : CellColouring w r :=
  fun i j => !(a i ⟨2 * r + 1 - j.val, by omega⟩)
private lemma flipColouring_invol {w r : ℕ} (a : CellColouring w r) :
    flipColouring (flipColouring a) = a := by
  funext i j
  simp only [flipColouring, Bool.not_not]
  congr 1; apply Fin.ext; dsimp only; omega
private lemma accessible_flip_bot_to_top {w r : ℕ} (a : CellColouring w r) (x y : ℕ)
    (h : accessible a false (x, r) (y, 0)) :
    accessible (flipColouring a) true (x, r + 1) (y, 2 * r + 1) := by
  rcases h with ⟨hu, hv, hpath⟩
  let f : Vertex → Vertex := fun p => (p.1, 2 * r + 1 - p.2)
  have hf_in : ∀ p : Vertex, (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = false) →
      (1 ≤ (f p).1 ∧ (f p).1 ≤ w ∧ (f p).2 < 2 * r + 2 ∧ colour (flipColouring a) (f p).1 (f p).2 = true) := by
    intro ⟨px, py⟩ ⟨h1, h2, h3, h4⟩
    dsimp only [f]
    refine ⟨h1, h2, by omega, ?_⟩
    have hx : 0 < px ∧ px ≤ w := ⟨by omega, h2⟩
    have hy' : 2 * r + 1 - py < 2 * r + 2 := by omega
    simp only [colour, dif_pos hx, dif_pos h3] at h4
    simp only [colour, dif_pos hx, dif_pos hy', flipColouring]
    have hidx : (⟨2 * r + 1 - (2 * r + 1 - py), by omega⟩ : Fin (2 * r + 2)) = ⟨py, h3⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hidx, h4]; rfl
  have hf_adj : ∀ p q : Vertex, p.2 < 2 * r + 2 → q.2 < 2 * r + 2 → adjacent p q → adjacent (f p) (f q) := by
    intro ⟨px, py⟩ ⟨qx, qy⟩ hp hq hadj
    unfold adjacent at hadj ⊢
    dsimp only [f] at *
    rcases hadj with h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · left; exact Prod.mk.injEq .. |>.mpr ⟨h.1, by omega⟩
    · right; right; right; exact Prod.mk.injEq .. |>.mpr ⟨h.1.symm, by omega⟩
    · right; right; left; exact Prod.mk.injEq .. |>.mpr ⟨h.1, by omega⟩
    · right; left; exact Prod.mk.injEq .. |>.mpr ⟨h.1.symm, by omega⟩
  have hf_path : ∀ p q : Vertex,
      Relation.ReflTransGen (fun u v =>
        (1 ≤ u.1 ∧ u.1 ≤ w ∧ u.2 < 2 * r + 2 ∧ colour a u.1 u.2 = false) ∧
        (1 ≤ v.1 ∧ v.1 ≤ w ∧ v.2 < 2 * r + 2 ∧ colour a v.1 v.2 = false) ∧ adjacent u v) p q →
      Relation.ReflTransGen (fun u v =>
        (1 ≤ u.1 ∧ u.1 ≤ w ∧ u.2 < 2 * r + 2 ∧ colour (flipColouring a) u.1 u.2 = true) ∧
        (1 ≤ v.1 ∧ v.1 ≤ w ∧ v.2 < 2 * r + 2 ∧ colour (flipColouring a) v.1 v.2 = true) ∧ adjacent u v) (f p) (f q) := by
    intro p q hpq
    induction hpq with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ⟨hf_in _ hstep.1, hf_in _ hstep.2.1, hf_adj _ _ hstep.1.2.2.1 hstep.2.1.2.2.1 hstep.2.2⟩
  have hfx : f (x, r) = (x, r + 1) := by simp only [f, Prod.mk.injEq, true_and]; omega
  have hfy : f (y, 0) = (y, 2 * r + 1) := by simp only [f, Prod.mk.injEq, true_and]; omega
  rw [← hfx, ← hfy]
  exact ⟨hf_in _ hu, hf_in _ hv, hf_path _ _ hpath⟩
private lemma top_arm_col_le_thetaZ2 (w r : ℕ) (x₀ : Fin w) :
    (countEvent (fun a : CellColouring w r => ∃ y : ℕ, accessible a true (x₀.val + 1, r + 1) (y, 2 * r + 1)) : ℝ) ≤
    (Fintype.card (CellColouring w r) : ℝ) * thetaZ2 r (1 / 2) := by
  let cX : ℤ := (x₀.val + 1 : ℤ)
  let cY : ℤ := ((r + 1 : ℕ) : ℤ)
  let emb : Fin w × Fin (2 * r + 2) → Z2 := fun p => ((p.1.val + 1 : ℤ) - cX, (p.2.val : ℤ) - cY)
  have hemb_inj : Function.Injective emb := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [emb, Prod.mk.injEq] at h
    have h1 : (i₁.val : ℤ) + 1 - cX = (i₂.val : ℤ) + 1 - cX := h.1
    have h2 : (j₁.val : ℤ) - cY = (j₂.val : ℤ) - cY := h.2
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext (by omega)
    rw [hi, hj]
  let Wgrid : Finset Z2 := (Finset.univ : Finset (Fin w × Fin (2 * r + 2))).image emb
  let Wall : Finset Z2 := Wgrid ∪ box r
  let TopZ2 : (Z2 → Bool) → Prop := fun ω =>
    ∃ z ∈ Wgrid, z.2 = (r : ℤ) ∧ ConnIn adjZ2 Wgrid ω true (0, 0) z
  have hTopZ2_dep : DependsOnZ2 Wgrid TopZ2 := fun ω₁ ω₂ heq => by
    unfold TopZ2
    constructor <;> rintro ⟨z, hz, hzr, hc⟩ <;>
      exact ⟨z, hz, hzr, by first | exact (connIn_dependsOn Wgrid true (0, 0) z ω₁ ω₂ heq).mp hc | exact (connIn_dependsOn Wgrid true (0, 0) z ω₁ ω₂ heq).mpr hc⟩
  have hTop_imp_arm : ∀ ω : Z2 → Bool, TopZ2 ω → armBox r ω := by
    intro ω ⟨z, _, hzr, P, hPh, hPl, hPm, hPc⟩
    have hz_ge : (r : ℤ) ≤ lInf z := by unfold lInf; exact le_trans (by rw [hzr]; exact le_abs_self _) (le_max_right _ _)
    rcases path_first_hit_dropLast (T := fun u => (r : ℤ) ≤ lInf u) hPh hPl hz_ge hPc with
      ⟨Q, wEnd, hQp, hQh, hQl, hw_ge, hQdrop, hQc⟩
    have hw_eq : lInf wEnd = (r : ℤ) := by
      by_cases hQ1 : Q = [wEnd]
      · rw [hQ1] at hQh; simp at hQh; subst hQh
        have h0 : lInf (0, 0) = 0 := by simp [lInf]
        omega
      · have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [wEnd] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = wEnd := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        have hdne : Q.dropLast ≠ [] := by intro hn; rw [hn, List.nil_append] at hQ_eq; exact hQ1 hQ_eq
        obtain ⟨prev, hprev⟩ : ∃ prev, Q.dropLast.getLast? = some prev :=
          ⟨Q.dropLast.getLast hdne, List.getLast?_eq_some_getLast hdne⟩
        have hadj : adjZ2 prev wEnd := by rw [hQ_eq] at hQc; exact (List.isChain_append.mp hQc).2.2 prev hprev wEnd rfl
        have hnot := hQdrop prev (List.mem_of_getLast? hprev)
        have hstep : lInf (wEnd - (0, 0)) ≤ lInf (prev - (0, 0)) + 1 := lInf_step_adjZ2 hadj
        have hsub0 : ∀ u : Z2, u - ((0 : ℤ), (0 : ℤ)) = u := fun u => by ext <;> simp
        rw [hsub0, hsub0] at hstep; omega
    refine ⟨wEnd, mem_bdyBox.mpr hw_eq, Q, hQh, hQl, ?_, hQc⟩
    intro x hx
    have hωx := (hPm x (hQp.subset hx)).2
    have hle : lInf x ≤ (r : ℤ) := by
      by_cases hxw : x = wEnd
      · subst x; exact le_of_eq hw_eq
      · have hQne : Q ≠ [] := by intro hn; simp [hn] at hQh
        have hQ_eq : Q = Q.dropLast ++ [wEnd] := by
          have hgl := List.dropLast_append_getLast hQne
          have hlast : Q.getLast hQne = wEnd := by rw [List.getLast?_eq_some_getLast hQne] at hQl; exact Option.some.inj hQl
          rw [← hlast]; exact hgl.symm
        rw [hQ_eq] at hx; rcases List.mem_append.mp hx with hxd | hxr
        · have := hQdrop x hxd; omega
        · simp at hxr; exact absurd hxr hxw
    exact ⟨mem_box.mpr hle, hωx⟩
  have harmBox_dep : DependsOnZ2 (box r) (armBox r) := fun ω₁ ω₂ heq => by
    unfold armBox
    constructor <;> rintro ⟨z, hz, hc⟩ <;>
      exact ⟨z, hz, by first | exact (connIn_dependsOn (box r) true (0, 0) z ω₁ ω₂ heq).mp hc | exact (connIn_dependsOn (box r) true (0, 0) z ω₁ ω₂ heq).mpr hc⟩
  have hprob_le : probZ2 Wgrid (fun _ => (1 / 2 : ℝ)) TopZ2 ≤ thetaZ2 r (1 / 2) := by
    rw [← probZ2_restrict (Finset.subset_union_left : Wgrid ⊆ Wall) _ hTopZ2_dep]
    refine le_trans (probZ2_mono (fun x _ => half_bounds x) hTop_imp_arm) ?_
    rw [probZ2_restrict (Finset.subset_union_right : box r ⊆ Wall) _ harmBox_dep]
    rfl
  let eIdx : (Fin w × Fin (2 * r + 2)) ≃ ↥Wgrid := Equiv.ofBijective
    (fun p => ⟨emb p, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩)
    ⟨fun p₁ p₂ h => hemb_inj (congrArg Subtype.val h),
     fun ⟨u, hu⟩ => by rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩⟩
  let eCfg : CellColouring w r ≃ (↥Wgrid → Bool) :=
    { toFun := fun a u => a (eIdx.symm u).1 (eIdx.symm u).2
      invFun := fun ω i j => ω (eIdx (i, j))
      left_inv := fun a => by funext i j; simp [Equiv.symm_apply_apply]
      right_inv := fun ω => by funext u; simp [Equiv.apply_symm_apply] }
  have hcard_eq : Fintype.card (CellColouring w r) = Fintype.card (↥Wgrid → Bool) := Fintype.card_congr eCfg
  have hcard_pos : (0 : ℝ) < (Fintype.card (CellColouring w r) : ℝ) := by
    rw [hcard_eq]; positivity
  have hacc_imp : ∀ a : CellColouring w r,
      (∃ y : ℕ, accessible a true (x₀.val + 1, r + 1) (y, 2 * r + 1)) →
      TopZ2 (extOf Wgrid (eCfg a)) := by
    rintro a ⟨y, hu, hv, hpath⟩
    let toZ2 : Vertex → Z2 := fun p => ((p.1 : ℤ) - cX, (p.2 : ℤ) - cY)
    have htoZ2_mem : ∀ p : Vertex, (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = true) →
        toZ2 p ∈ Wgrid ∧ extOf Wgrid (eCfg a) (toZ2 p) = true := by
      intro ⟨px, py⟩ ⟨h1, h2, h3, h4⟩
      let idx : Fin w × Fin (2 * r + 2) := (⟨px - 1, by omega⟩, ⟨py, h3⟩)
      have hemb_eq : emb idx = toZ2 (px, py) := by
        simp only [emb, toZ2, idx, Prod.mk.injEq, and_true]; omega
      have hmem : toZ2 (px, py) ∈ Wgrid := by
        rw [← hemb_eq]; exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
      refine ⟨hmem, ?_⟩
      rw [extOf_mem _ hmem]
      have hidx_eq : eIdx.symm ⟨toZ2 (px, py), hmem⟩ = idx := by
        apply eIdx.injective; rw [eIdx.apply_symm_apply]; exact Subtype.ext hemb_eq.symm
      change a (eIdx.symm ⟨toZ2 (px, py), hmem⟩).1 (eIdx.symm ⟨toZ2 (px, py), hmem⟩).2 = true
      rw [hidx_eq]
      have hx : 0 < px ∧ px ≤ w := ⟨by omega, h2⟩
      simpa [colour, dif_pos hx, dif_pos h3] using h4
    have htoZ2_adj : ∀ p q : Vertex, adjacent p q → adjZ2 (toZ2 p) (toZ2 q) := by
      intro ⟨px, py⟩ ⟨qx, qy⟩ hadj
      unfold adjacent at hadj; unfold adjZ2 toZ2
      rcases hadj with h | h | h | h <;> simp only [Prod.mk.injEq] at h
      · right; exact ⟨by omega, by rw [show ((px : ℤ) - cX) - ((qx : ℤ) - cX) = -1 by omega]; norm_num⟩
      · left; exact ⟨by omega, by rw [show ((py : ℤ) - cY) - ((qy : ℤ) - cY) = -1 by omega]; norm_num⟩
      · right; exact ⟨by omega, by rw [show ((px : ℤ) - cX) - ((qx : ℤ) - cX) = 1 by omega]; norm_num⟩
      · left; exact ⟨by omega, by rw [show ((py : ℤ) - cY) - ((qy : ℤ) - cY) = 1 by omega]; norm_num⟩
    have hconn : ∀ p q : Vertex,
        Relation.ReflTransGen (fun u v =>
          (1 ≤ u.1 ∧ u.1 ≤ w ∧ u.2 < 2 * r + 2 ∧ colour a u.1 u.2 = true) ∧
          (1 ≤ v.1 ∧ v.1 ≤ w ∧ v.2 < 2 * r + 2 ∧ colour a v.1 v.2 = true) ∧ adjacent u v) p q →
        (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = true) →
        ConnIn adjZ2 Wgrid (extOf Wgrid (eCfg a)) true (toZ2 p) (toZ2 q) := by
      intro p q hpq hp
      induction hpq with
      | refl => exact connIn_refl (htoZ2_mem p hp).1 (htoZ2_mem p hp).2
      | tail _ hstep ih =>
        have hstep_conn : ConnIn adjZ2 Wgrid (extOf Wgrid (eCfg a)) true (toZ2 _) (toZ2 _) :=
          ⟨[toZ2 _, toZ2 _], rfl, rfl, by
            intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact htoZ2_mem _ hstep.1
            · exact htoZ2_mem _ hstep.2.1,
            List.isChain_cons_cons.mpr ⟨htoZ2_adj _ _ hstep.2.2, List.isChain_singleton _⟩⟩
        exact connIn_trans ih hstep_conn
    have h0 : toZ2 (x₀.val + 1, r + 1) = (0, 0) := by
      simp only [toZ2, cX, cY, Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    have hz : (toZ2 (y, 2 * r + 1)).2 = (r : ℤ) := by dsimp [toZ2, cY]; omega
    exact ⟨toZ2 (y, 2 * r + 1), (htoZ2_mem _ hv).1, hz, h0 ▸ hconn _ _ hpath hu⟩
  have hdiv_le : (countEvent (fun a : CellColouring w r => ∃ y : ℕ, accessible a true (x₀.val + 1, r + 1) (y, 2 * r + 1)) : ℝ) /
      (Fintype.card (CellColouring w r) : ℝ) ≤ thetaZ2 r (1 / 2) := by
    rw [hcard_eq]
    refine le_trans ?_ hprob_le
    unfold probZ2
    rw [prob_half_eq_card_div]
    have hsub_den : ∀ (i₁ i₂ : Fintype (↥Wgrid → Bool)),
        ((@Fintype.card _ i₁ : ℕ) : ℝ) = ((@Fintype.card _ i₂ : ℕ) : ℝ) := fun i₁ i₂ =>
      congrArg (fun i => ((@Fintype.card _ i : ℕ) : ℝ)) (Subsingleton.elim i₁ i₂)
    conv_lhs => rw [hsub_den _ (@Pi.instFintype (↥Wgrid) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b)) (Finset.Subtype.fintype Wgrid) (fun _ => Bool.fintype))]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)
    exact_mod_cast (by
      unfold countEvent
      refine Finset.card_le_card_of_injOn eCfg (fun a ha => ?_) (fun a₁ _ a₂ _ h => eCfg.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hacc_imp a ha)
  exact (div_le_iff₀ hcard_pos).mp hdiv_le |>.trans_eq (mul_comm _ _)
private theorem main_H3 : OMA.R_mo_463658_R1.H3 := by
  rcases thetaZ2_exp_decay_half with ⟨C₀, hC₀, c, hc, hdecay⟩
  let C : ℝ := max (2 * C₀) (1 / c)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun w r => ?_⟩
  let topArm : Fin w → CellColouring w r → Prop := fun x₀ a =>
    ∃ y : ℕ, accessible a true (x₀.val + 1, r + 1) (y, 2 * r + 1)
  let botArm : Fin w → CellColouring w r → Prop := fun x₀ a =>
    ∃ y : ℕ, accessible a false (x₀.val + 1, r) (y, 0)
  have harm_sub : Finset.univ.filter (@arm w r) ⊆
      (Finset.univ : Finset (Fin w)).biUnion (fun x₀ => Finset.univ.filter (topArm x₀)) ∪
      (Finset.univ : Finset (Fin w)).biUnion (fun x₀ => Finset.univ.filter (botArm x₀)) := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨x, y, htop | hbot⟩
    · have hx := htop.1
      have hx_lt : x - 1 < w := by omega
      have hx_eq : (x - 1) + 1 = x := by omega
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨x - 1, hx_lt⟩, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, by simpa [hx_eq] using htop⟩
    · have hx := hbot.1
      have hx_lt : x - 1 < w := by omega
      have hx_eq : (x - 1) + 1 = x := by omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨x - 1, hx_lt⟩, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, by simpa [hx_eq] using hbot⟩
  have hbot_le_top : ∀ x₀ : Fin w, countEvent (botArm x₀) ≤ countEvent (topArm x₀) := fun x₀ => by
    unfold countEvent
    refine Finset.card_le_card_of_injOn flipColouring (fun a ha => ?_)
      (fun a₁ _ a₂ _ h => by have := congrArg flipColouring h; simpa [flipColouring_invol] using this)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨y, hbot⟩
    exact ⟨y, accessible_flip_bot_to_top a (x₀.val + 1) y hbot⟩
  have hcard_union : countEvent (@arm w r) ≤
      ∑ x₀ : Fin w, countEvent (topArm x₀) + ∑ x₀ : Fin w, countEvent (botArm x₀) := by
    unfold countEvent
    refine le_trans (Finset.card_le_card harm_sub) ?_
    refine le_trans (Finset.card_union_le _ _) ?_
    exact add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hreal_bound : (countEvent (@arm w r) : ℝ) ≤
      (Fintype.card (CellColouring w r) : ℝ) * (2 * (w : ℝ) * thetaZ2 r (1 / 2)) := by
    have h1 : (countEvent (@arm w r) : ℝ) ≤
        ∑ x₀ : Fin w, (countEvent (topArm x₀) : ℝ) + ∑ x₀ : Fin w, (countEvent (botArm x₀) : ℝ) := by
      exact_mod_cast hcard_union
    have h2 : ∑ x₀ : Fin w, (countEvent (topArm x₀) : ℝ) ≤
        ∑ _x₀ : Fin w, (Fintype.card (CellColouring w r) : ℝ) * thetaZ2 r (1 / 2) :=
      Finset.sum_le_sum fun x₀ _ => top_arm_col_le_thetaZ2 w r x₀
    have h3 : ∑ x₀ : Fin w, (countEvent (botArm x₀) : ℝ) ≤
        ∑ _x₀ : Fin w, (Fintype.card (CellColouring w r) : ℝ) * thetaZ2 r (1 / 2) :=
      Finset.sum_le_sum fun x₀ _ => le_trans (by exact_mod_cast hbot_le_top x₀) (top_arm_col_le_thetaZ2 w r x₀)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2 h3
    linarith
  have hexp_le : Real.exp (-c * (r : ℝ)) ≤ Real.exp (-(r : ℝ) / C) := by
    refine Real.exp_le_exp.mpr ?_
    have h1c : 1 / C ≤ c := by
      rw [div_le_iff₀ hC_pos]
      have h2 := le_max_right (2 * C₀) (1 / c)
      have h3 : 1 / c ≤ C := h2
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hc)
      rw [mul_one_div_cancel (ne_of_gt hc)] at h4
      linarith
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hmul := mul_le_mul_of_nonneg_right h1c hr0
    have heq : 1 / C * (r : ℝ) = (r : ℝ) / C := by ring
    have heq2 : -(r : ℝ) / C = -((r : ℝ) / C) := neg_div _ _
    linarith
  have h2C0 : 2 * C₀ ≤ C := le_max_left _ _
  have hfin : 2 * (w : ℝ) * thetaZ2 r (1 / 2) ≤ C * (w : ℝ) * Real.exp (-(r : ℝ) / C) := by
    have h1 := hdecay r
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hexp0 : (0 : ℝ) ≤ Real.exp (-(r : ℝ) / C) := le_of_lt (Real.exp_pos _)
    have h2 : 2 * (w : ℝ) * thetaZ2 r (1 / 2) ≤ 2 * (w : ℝ) * (C₀ * Real.exp (-c * (r : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (w : ℝ) * (C₀ * Real.exp (-c * (r : ℝ))) ≤ 2 * (w : ℝ) * (C₀ * Real.exp (-(r : ℝ) / C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC₀)) (by positivity)
    have h4 : (2 * C₀) * ((w : ℝ) * Real.exp (-(r : ℝ) / C)) ≤ C * ((w : ℝ) * Real.exp (-(r : ℝ) / C)) :=
      mul_le_mul_of_nonneg_right h2C0 (mul_nonneg hw0 hexp0)
    linarith
  refine le_trans hreal_bound ?_
  exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
end MainReduction
end OMA.P_mo_463658_R1_H3
theorem OMA.solution : type_of% @OMA.S_mo_463658.main :=
  OMA.R_mo_463658_R1.main OMA.P_mo_463658_R1_H1.sol OMA.P_mo_463658_R1_H2.sol OMA.P_mo_463658_R1_H3.main_H3
