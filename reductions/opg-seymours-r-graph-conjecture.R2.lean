import OMAStatements.S_opg_seymours_r_graph_conjecture

-- Reduction along the extended Tashkinov construction of Guangming Jing, arXiv:2308.15588v7.
-- Let C be the missing-color closure, A the extension by two-color ears, and T the iterated stages.
-- This split isolates elementarity from the argument that a maximal stage gives the density bound.
namespace OMA.R_opg_seymours_r_graph_conjecture_R2

open scoped Sym2

/-- In a critical extension, each admissible positive stage is elementary. -/
def H1 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    let B :=
      ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
        ∀ c a d n, P s c → 1 ≤ n →
        (M s c (p e).1 a ∨ M s c (p e).2 a) → 7 ≤ (T s c e a d 0).card →
        ∀ x ∈ T s c e a d n, ∀ y ∈ T s c e a d n, x ≠ y → ∀ b, M s c x b → ¬ M s c y b
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    B

/-- Elementarity of admissible stages gives the chromatic index bound by stage growth and counting. -/
def H2 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    let B :=
      ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
        ∀ c a d n, P s c → 1 ≤ n →
        (M s c (p e).1 a ∨ M s c (p e).2 a) → 7 ≤ (T s c e a d 0).card →
        ∀ x ∈ T s c e a d n, ∀ y ∈ T s c e a d n, x ≠ y → ∀ b, M s c x b → ¬ M s c y b
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    (∀ S : Finset V, Odd S.card → 3 ≤ S.card →
      2 * (Finset.univ.filter fun e => (p e).1 ∈ S ∧ (p e).2 ∈ S).card ≤ k * (S.card - 1)) →
    B → ∃ c, P Finset.univ c

theorem colorFromDegreeAndDensity : H1 → H2 → (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) := by
  intro h1 h2 V E _ _ _ ends hl k hd hS
  classical
  let p (e : E) := (ends e).out
  have hp (e : E) : s((p e).1, (p e).2) = ends e := (ends e).out_eq
  have hm (e : E) (v : V) : v ∈ ends e ↔ (p e).1 = v ∨ (p e).2 = v := by
    rw [← hp e]
    simp only [Sym2.mem_iff, eq_comm (a := v)]
  have hloop (e : E) : (p e).1 ≠ (p e).2 := fun he =>
    hl e (hp e ▸ Sym2.mk_isDiag_iff.mpr he)
  have hdeg (v : V) : (Finset.univ.filter fun e => (p e).1 = v ∨ (p e).2 = v).card + 1 ≤ k := by
    simpa only [hm] using hd v
  have hcount (S : Finset V) (ho : Odd S.card) (hs : 3 ≤ S.card) :
      2 * (Finset.univ.filter fun e => (p e).1 ∈ S ∧ (p e).2 ∈ S).card ≤ k * (S.card - 1) := by
    have hfilter : (Finset.univ.filter fun e => (p e).1 ∈ S ∧ (p e).2 ∈ S) =
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
      constructor
      · rintro ⟨ha, hb⟩ v (rfl | rfl)
        · exact ha
        · exact hb
      · intro h
        exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
    rw [hfilter]
    have heq : 2 * (S.card / 2) = S.card - 1 := by
      obtain ⟨m, hm⟩ := ho
      omega
    calc
      _ ≤ 2 * (k * (S.card / 2)) := Nat.mul_le_mul_left 2 (hS S (by omega))
      _ = _ := by rw [← heq]; ac_rfl
  obtain ⟨c, hc⟩ := h2 V E p k hloop hdeg hcount (h1 V E p k hloop hdeg)
  refine ⟨c, fun e f hne ⟨v, he, hf⟩ => ?_⟩
  exact hc e (Finset.mem_univ _) f (Finset.mem_univ _) hne
    ⟨v, (hm e v).mp he, (hm f v).mp hf⟩

-- Seymour incidence counts from open-math-agents reduction R1, credit @lzvxck.
private theorem count_ends {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (z : Sym2 V)
    (hz : ¬ z.IsDiag) :
    (S.filter (fun v => v ∈ z)).card =
      2 * (if ∀ v : V, v ∈ z → v ∈ S then 1 else 0) +
      (if (∃ v : V, v ∈ z ∧ v ∈ S) ∧ ∃ v : V, v ∈ z ∧ v ∉ S then 1 else 0) := by
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hz
    have h1 : (∀ v : V, v ∈ s(a, b) → v ∈ S) ↔ (a ∈ S ∧ b ∈ S) := by simp [Sym2.mem_iff]
    have h2 : ((∃ v : V, v ∈ s(a, b) ∧ v ∈ S) ∧ ∃ v : V, v ∈ s(a, b) ∧ v ∉ S) ↔
        ((a ∈ S ∨ b ∈ S) ∧ (a ∉ S ∨ b ∉ S)) := by simp [Sym2.mem_iff]
    simp only [h1, h2]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have : S.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp_all
      rw [this, Finset.card_pair hab]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = {a} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
        · rintro rfl; simp_all
      rw [this]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = {b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
        · rintro rfl; simp_all
      rw [this]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = ∅ := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl | rfl⟩ <;> simp_all
      rw [this]; simp [ha, hb]

private theorem double_count {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (S : Finset V) :
    ∑ v ∈ S, (Finset.univ.filter fun e => v ∈ ends e).card =
      2 * (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card +
      (Finset.univ.filter fun e =>
          (∃ v : V, v ∈ ends e ∧ v ∈ S) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ S).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.card_filter, count_ends S (ends e) (hloop e)]


theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_r_graph_conjecture.main := by
  intro h1 h2 V E _ _ _ ends hloop r hreg hodd
  refine colorFromDegreeAndDensity h1 h2 V E ends hloop (r + 1) (fun v => by rw [hreg v]) fun S _ => ?_
  have hdc := double_count ends hloop S
  simp only [hreg, Finset.sum_const, smul_eq_mul] at hdc
  set I := (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card
  set C := (Finset.univ.filter fun e =>
        (∃ v : V, v ∈ ends e ∧ v ∈ S) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ S).card
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' S.card
  · rw [hm] at hdc ⊢
    rw [show 2 * m / 2 = m by omega]
    nlinarith
  · have hcut : r ≤ C := hodd S ⟨m, hm⟩
    rw [hm] at hdc ⊢
    rw [show (2 * m + 1) / 2 = m by omega]
    nlinarith

end OMA.R_opg_seymours_r_graph_conjecture_R2
